-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_physical_coin_history
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:22:18.746067+00:00
-- url     : https://prove2.me/submissions/6e4173e4-1209-4f8a-8573-4144bfcc677d

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

open DynBrooks DynApproxIdx.Main.NativeFIFO

private theorem wordPrefix {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω : ℕ → BitVec w) (n : ℕ) :
    lanePrefix ask s (List.ofFn fun i : Fin n => ω i) = chronologicalLanes ask s ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    change ((List.ofFn fun i : Fin n => ω i) ++ [ω n]).foldl (laneSupply ask) (.initial s) = _
    rw [List.foldl_append]
    change laneSupply ask (lanePrefix ask s (List.ofFn fun i : Fin n => ω i)) (ω n) = _
    rw [ih]
    rfl

private theorem requestAt {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω : ℕ → BitVec w) (n : ℕ) :
    demandAt (pairedLaneDemand ask s) ω n =
      (ask (chronologicalLanes ask s ω n).state).map fun q => (chronologicalLanes ask s ω n).key q := by
  simp only [demandAt, pairedLaneDemand, wordPrefix]

private theorem matchCall {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω v : ℕ → BitVec w) (h : DemandMatches (pairedLaneDemand ask s) ω v) (r : ℕ) :
    chronologicalLanes ask s ω r = virtualLanes ask s v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [chronologicalLanes, virtualLanes, ← ih]
    cases hq : ask (chronologicalLanes ask s ω r).state with
    | none => simp [laneSupply, hq]
    | some q =>
      have hw := h r ((chronologicalLanes ask s ω r).key q) (by simp [requestAt, hq])
      simp [laneSupply, hq, hw]

private theorem silentPos {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (ω : ℕ→BitVec w) (s : HostCursor w) (hc : coinHere L s=false) :
    (hostTick L ops last ω s).machine.cpu.coinPos=s.machine.cpu.coinPos := by
  classical
  by_cases blocked:BankCompleted L s.machine
  · simp only [hostTick,blocked,if_true]
    split <;> try rfl
    split <;> rfl
  · simp only [hostTick,blocked,if_false]
    cases h:L[s.machine.cpu.pc]? with
    | none => simp [bankStep,h]
    | some i =>
      cases i with
      | core cmd =>
        cases cmd with
        | coin x => simp [coinHere,h] at hc
        | read x => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode]; split <;> rfl
        | bltz i target => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode]; split <;> rfl
        | _ => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode,Config.assign]
      | _ => simp [bankStep,h,Config.assign]

private theorem coinIncrements {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (ω : ℕ→BitVec w) (s : HostCursor w) (hc : coinHere L s=true) :
    (hostTick L ops last ω s).machine.cpu.coinPos=s.machine.cpu.coinPos+1 := by
  obtain ⟨i,atCoin⟩ : ∃ i,L[s.machine.cpu.pc]?=some (.core (.coin i)) := by
    cases h:L[s.machine.cpu.pc]? with
    | none => simp [coinHere,h] at hc
    | some instr =>
      cases instr with
      | core op =>
        cases op <;> try simp [coinHere,h] at hc
        exact ⟨_,rfl⟩
      | _ => simp [coinHere,h] at hc
  have working : ¬BankCompleted L s.machine := by
    rintro ⟨⟨j,hj⟩,_⟩
    rw [atCoin] at hj
    cases hj
  simp [hostTick,working,bankStep,atCoin,step,List.getElem?_map,BankInstr.coreOpcode]

private def history {α : Type} (f : α→α) (coin : α→Bool) (tag : α→ℕ) (s : α) (t : ℕ) : List ℕ :=
  ((List.range t).filter fun i=>coin (f^[i] s)).map fun i=>tag (f^[i] s)

private theorem history_succ {α : Type} (f : α→α) (coin : α→Bool) (tag : α→ℕ) (s : α) (t : ℕ) :
    history f coin tag s (t+1)=history f coin tag s t++(if coin (f^[t] s) then [tag (f^[t] s)] else []) := by
  simp only [history,List.range_succ,List.filter_append,List.map_append]
  cases hc:coin (f^[t] s) <;> simp [hc]

private structure Prefix {w : ℕ} (tick : HostCursor w→HostCursor w) (L : BankProgram)
    (z : LaneCursor (HostCursor w)) (now : HostCursor w) (seen : List ℕ) : Prop where
  cursor : now.machine.cpu.coinPos=seen.length
  counts : ∀ b,z.seen b=seen.count b
  interval : ∃ d,tick^[d] z.state=now ∧ ∀ i<d,coinHere L (tick^[i] z.state)=false

private theorem atCoin (scan : OracleScanSpec) {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (tag : ℕ→ℕ→ℕ) (ω : ℕ→BitVec w) (z : LaneCursor (HostCursor w)) (now : HostCursor w) (seen : List ℕ)
    (p : Prefix (hostTick L ops last ω) L z now seen) (hc : coinHere L now=true) :
    ∃ q,hostOracle L ops last tag z.state=some q ∧ q.lane=tag now.operation now.machine.cpu.pc ∧
       q.resume (ω now.machine.cpu.coinPos)=hostTick L ops last ω now := by
  let f:=hostTick L ops last ω
  obtain ⟨d,(endGap : f^[d] z.state=now),quiet⟩:=p.interval
  have behavior:=scan w L ops last tag z.state ω
  change (match hostOracle L ops last tag z.state with
    | none=>_ | some _=>_) at behavior
  cases hq:hostOracle L ops last tag z.state with
  | none =>
    rw [hq] at behavior
    obtain ⟨silent,_⟩:=behavior d
    change coinHere L (f^[d] z.state)=false at silent
    rw [endGap,hc] at silent
    contradiction
  | some q =>
    rw [hq] at behavior
    obtain ⟨n,before,found,who,cursor,resume⟩:=behavior
    change coinHere L (f^[n] z.state)=true at found
    have same : n=d := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have silent:=quiet n h
        rw [found] at silent
        contradiction
      · have silent:=before d h
        change coinHere L (f^[d] z.state)=false at silent
        rw [endGap,hc] at silent
        contradiction
    subst n
    change q.lane=tag (f^[d] z.state).operation (f^[d] z.state).machine.cpu.pc at who
    change (f^[d] z.state).machine.cpu.coinPos=z.state.machine.cpu.coinPos at cursor
    change f^[d+1] z.state=q.resume (ω z.state.machine.cpu.coinPos) at resume
    rw [Function.iterate_succ_apply',endGap] at resume
    rw [endGap] at who cursor
    exact ⟨q,rfl,who,by rw [cursor];exact resume.symm⟩

private theorem stoppedAt (scan : OracleScanSpec) {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (tag : ℕ→ℕ→ℕ) (ω : ℕ→BitVec w) (s : HostCursor w) (t : ℕ) (z : LaneCursor (HostCursor w)) (seen : List ℕ)
    (p : Prefix (hostTick L ops last ω) L z ((hostTick L ops last ω)^[t] s) seen) :
    hostOracle L ops last tag z.state=none ↔ ∀ (m : ℕ), t ≤ m → coinHere L ((hostTick L ops last ω)^[m] s)=false := by
  let f:=hostTick L ops last ω
  obtain ⟨d,(endGap : f^[d] z.state=f^[t] s),quiet⟩:=p.interval
  have behavior:=scan w L ops last tag z.state ω
  change (match hostOracle L ops last tag z.state with | none=>_ | some _=>_) at behavior
  have ahead (r : ℕ) : f^[r+d] z.state=f^[r+t] s := by rw [Function.iterate_add_apply,Function.iterate_add_apply,endGap]
  constructor
  · intro h m hm
    rw [h] at behavior
    have silent:coinHere L (f^[m-t+d] z.state)=false:=(behavior (m-t+d)).1
    rw [ahead,show m-t+t=m by omega] at silent
    exact silent
  · intro after
    cases hq:hostOracle L ops last tag z.state with
    | none => rfl
    | some q =>
      rw [hq] at behavior
      obtain ⟨n,_,found,_,_,_⟩:=behavior
      change coinHere L (f^[n] z.state)=true at found
      by_cases hn:n<d
      · have bad:=quiet n hn
        rw [found] at bad
        contradiction
      · have silent:=after (n-d+t) (by omega)
        have same := ahead (n-d)
        rw [show n-d+d=n by omega] at same
        change coinHere L (f^[n-d+t] s)=false at silent
        rw [←same,found] at silent
        contradiction

private theorem aligned (scan : OracleScanSpec) {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (tag : ℕ→ℕ→ℕ) (s : HostCursor w) (start : s.machine.cpu.coinPos=0) (ω : ℕ→BitVec w) (t : ℕ) :
    let f:=hostTick L ops last ω;let ask:=hostOracle (w:=w) L ops last tag;
    let H:=history f (coinHere L) (fun u=>tag u.operation u.machine.cpu.pc) s t;
    Prefix f L (chronologicalLanes ask s ω H.length) (f^[t] s) H := by
  let f:=hostTick L ops last ω
  let ask:=hostOracle (w:=w) L ops last tag
  let lab:=fun (u : HostCursor w)=>tag u.operation u.machine.cpu.pc
  let H:=history f (coinHere L) lab s
  change Prefix f L (chronologicalLanes ask s ω (H t).length) (f^[t] s) (H t)
  induction t with
  | zero => exact ⟨start,fun _=>rfl,⟨0,rfl,by omega⟩⟩
  | succ t ih =>
    let c:=f^[t] s
    let z:=chronologicalLanes ask s ω (H t).length
    change Prefix f L z c (H t) at ih
    have update:H (t+1)=H t++(if coinHere L c then [lab c] else []) := history_succ ..
    rw [Function.iterate_succ_apply']
    change Prefix f L (chronologicalLanes ask s ω (H (t+1)).length) (f c) (H (t+1))
    cases hc:coinHere L c with
    | false =>
      simp only [hc,Bool.false_eq_true,if_false,List.append_nil] at update
      rw [update]
      obtain ⟨d,endGap,quiet⟩:=ih.interval
      refine ⟨(silentPos L ops last ω c hc).trans ih.cursor,ih.counts,⟨d+1,?_,?_⟩⟩
      · rw [Function.iterate_succ_apply',endGap]
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with smaller|equal
        · exact quiet i smaller
        · subst i;rw [endGap];exact hc
    | true =>
      simp only [hc,if_true] at update
      obtain ⟨q,(hq : ask z.state=some q),(label : q.lane=lab c),resume⟩:=atCoin scan L ops last tag ω z c (H t) ih hc
      rw [update]
      have hz:chronologicalLanes ask s ω ((H t++[lab c]).length)=z.feed q (ω (H t).length) := by
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,chronologicalLanes]
        change laneSupply ask z (ω (H t).length)=_
        simp [laneSupply,hq]
      rw [hz]
      refine ⟨?_,?_,⟨0,?_,by omega⟩⟩
      · change (hostTick L ops last ω c).machine.cpu.coinPos=_
        simp [coinIncrements _ _ _ _ _ hc,ih.cursor]
      · intro b
        by_cases hit:b=q.lane
        · subst b;simp [LaneCursor.feed,ih.counts,label]
        · have distinct:b≠lab c:=fun e=>hit (e.trans label.symm)
          simp [LaneCursor.feed,Function.update_of_ne hit,ih.counts,Ne.symm distinct]
      · change q.resume (ω (H t).length)=f c
        rw [←ih.cursor];exact resume

theorem solution (scan : OracleScanSpec) {w : ℕ} (L : BankProgram)
    (ops : List (List ℕ)) (last : ℕ) (tag : ℕ→ℕ→ℕ) (s : HostCursor w) (start : s.machine.cpu.coinPos=0)
    (ω v : ℕ→BitVec w) (pairing : DemandMatches (pairedLaneDemand (hostOracle L ops last tag) s) ω v) :
    let ask:=hostOracle (w:=w) L ops last tag;let tick:=hostTick L ops last ω;let host:=fun t=>tick^[t] s;
    let label:=fun t=>tag (host t).operation (host t).machine.cpu.pc;
    let history:=fun t=>((List.range t).filter fun i=>coinHere L (host i)).map label;
    ∀ t, let H:=history t;let z:=virtualLanes ask s v H.length;
      (host t).machine.cpu.coinPos=H.length ∧ (∀ b,z.seen b=H.count b) ∧
      (ask z.state=none ↔ ∀ (m : ℕ), t ≤ m → coinHere L (host m)=false) ∧
      (coinHere L (host t)=true → ∃ q, ask z.state=some q ∧ q.lane=label t ∧
        ω (host t).machine.cpu.coinPos=v (Nat.pair (label t) (H.count (label t))) ∧
        q.resume (ω (host t).machine.cpu.coinPos)=host (t+1)) := by
  dsimp only
  intro t
  let f:=hostTick L ops last ω
  let ask:=hostOracle (w:=w) L ops last tag
  let now:=f^[t] s
  let H:=history f (coinHere L) (fun u=>tag u.operation u.machine.cpu.pc) s t
  let z:=chronologicalLanes ask s ω H.length
  have p : Prefix f L z now H := aligned scan L ops last tag s start ω t
  change now.machine.cpu.coinPos=H.length ∧ (∀ b,(virtualLanes ask s v H.length).seen b=H.count b) ∧
    (ask (virtualLanes ask s v H.length).state=none ↔ ∀ (m : ℕ), t ≤ m → coinHere L (f^[m] s)=false) ∧ _
  rw [←matchCall ask s ω v pairing H.length]
  refine ⟨p.cursor,p.counts,stoppedAt scan L ops last tag ω s t z H p,?_⟩
  intro hc
  obtain ⟨q,(hq : ask z.state=some q),who,resume⟩:=atCoin scan L ops last tag ω z now H p hc
  refine ⟨q,?_,who,?_,?_⟩
  · change ask (virtualLanes ask s v H.length).state=some q
    rw [←matchCall ask s ω v pairing H.length];exact hq
  · have key:demandAt (pairedLaneDemand ask s) ω H.length=some (z.key q) := by
      rw [requestAt];change (ask z.state).map (fun q=>z.key q)=_;rw [hq];rfl
    have word:=pairing H.length (z.key q) key
    change ω now.machine.cpu.coinPos=v (Nat.pair (tag now.operation now.machine.cpu.pc) (H.count _))
    rw [p.cursor,←who,←p.counts];exact word
  · change q.resume (ω now.machine.cpu.coinPos)=f^[t+1] s
    rw [Function.iterate_succ_apply'];exact resume
