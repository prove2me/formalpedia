-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_context_boundaries
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:24:25.669297+00:00
-- url     : https://prove2.me/submissions/ba8ed9ff-789a-43a3-aa42-a488fc5a1c5d

import Definitions.hex_59.hex_e6.Def_DynApproxIdx_Main_NativeRunContext
open DynApproxIdx.Main DynBrooks PMEdits.Main
private abbrev W := List ParseSymbol
private theorem ends_spec (s : W) (i : ℕ) :
    i∈layerRunEnds s ↔ i < s.length ∧ s[i]?≠s[i+1]? := by
  induction s generalizing i with
  | nil => simp [layerRunEnds]
  | cons x xs ih =>
    have zero : 0∉(layerRunEnds xs).map (1+·) := by simp
    cases i with
    | zero =>
      by_cases q : xs.head?=some x
      · simp [layerRunEnds,q,zero,←List.head?_eq_getElem?]
      · simp [layerRunEnds,q,zero,←List.head?_eq_getElem?,Ne.symm q]
    | succ i =>
      have mem : i+1∈(layerRunEnds xs).map (1+·) ↔ i∈layerRunEnds xs := by
        constructor
        · intro h
          obtain ⟨t,tin,eq⟩ := List.mem_map.mp h
          have et : t=i := by omega
          exact et ▸ tin
        · intro h; exact List.mem_map.mpr ⟨i,h,by omega⟩
      by_cases q : xs.head?=some x <;> simp [layerRunEnds,q,mem,ih]
private theorem rank_split (s : W) (i j : ℕ) (le : i ≤ j) :
    tokenRunRank s j=tokenRunRank s i+(tokenRunChanges s i j).card := by
  have join : tokenRunChanges s 0 j=tokenRunChanges s 0 i ∪ tokenRunChanges s i j := by
    ext x
    by_cases edge : x∈(layerRunEnds s).toFinset <;> simp only [tokenRunChanges,Finset.mem_inter,Finset.mem_union,Finset.mem_Ico,edge,Nat.zero_le,true_and,false_and,or_self]; omega
  have disj : Disjoint (tokenRunChanges s 0 i) (tokenRunChanges s i j) := by
    apply Finset.disjoint_left.mpr
    intro x h g
    simp only [tokenRunChanges,Finset.mem_inter,Finset.mem_Ico] at h g;omega
  rw [tokenRunRank,join,Finset.card_union_of_disjoint disj];rfl
private theorem rank_mono (s : W) {i j : ℕ} (le : i ≤ j) : tokenRunRank s i ≤ tokenRunRank s j := by
  rw [rank_split s i j le];omega
private theorem rank_real {s : W} {i : ℕ} (real : i<s.length) : tokenRunRank s i < tokenRunRank s s.length := by
  let last:=s.length-1
  have endok : last<s.length := by dsimp [last];omega
  have edge : last∈layerRunEnds s := (ends_spec _ _).mpr ⟨endok,by rw [List.getElem?_eq_getElem endok,List.getElem?_eq_none_iff.mpr (by dsimp [last];omega)];simp⟩
  have mem : last∈tokenRunChanges s i s.length := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr edge,Finset.mem_Ico.mpr ⟨by dsimp [last];omega,endok⟩⟩
  have h := Finset.card_pos.mpr ⟨last,mem⟩
  rw [rank_split s i _ real.le];omega
private theorem begin_limit (s : W) (r : ℕ) : tokenRunBegin s r ≤ s.length :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
private theorem before {s : W} {i : ℕ} (h : i<s.length) (r : ℕ) :
    i<tokenRunBegin s r ↔ tokenRunRank s i<r := by
  let U:=(Finset.range s.length).filter (fun j => tokenRunRank s j<r)
  change i<U.card ↔ _
  constructor
  · intro l
    by_contra miss
    have sub : U ⊆ Finset.range i := by
      intro j jm
      obtain ⟨_,jr⟩ := Finset.mem_filter.mp jm
      apply Finset.mem_range.mpr
      by_contra no
      have m := rank_mono s (show i≤j by omega)
      omega
    have card := Finset.card_le_card sub
    rw [Finset.card_range] at card;omega
  · intro low
    have sub : Finset.range (i+1) ⊆ U := by
      intro j jm
      have le : j ≤ i := by have a:=Finset.mem_range.mp jm;omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(rank_mono s le).trans_lt low⟩
    have card := Finset.card_le_card sub
    rwa [Finset.card_range] at card
private theorem limit_total (s : W) (r : ℕ) :
    tokenRunBegin s (min (tokenRunRank s s.length) r)=tokenRunBegin s r := by
  unfold tokenRunBegin
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  constructor
  · tauto
  · rintro ⟨hi,lt⟩;exact ⟨hi,rank_real hi,lt⟩
private theorem limits (s : W) (i radius : ℕ) (valid : i<s.length) :
    localRunLeft s i radius=tokenRunBegin s (tokenRunRank s i-radius) ∧
    localRunRight s i radius+1=tokenRunBegin s (min (tokenRunRank s s.length) (tokenRunRank s i+radius+1)) := by
  let q:=tokenRunBegin s (tokenRunRank s i-radius)
  let m:=tokenRunBegin s (tokenRunRank s i+radius+1)
  have qi : q ≤ i := by
    by_contra! h
    have low := (before valid _).mp h
    omega
  have qb : tokenRunRank s i-radius ≤ tokenRunRank s q := by
    by_contra! h
    have impossible := (before (s:=s) (i:=q) (by omega) _).mpr h
    change q<q at impossible
    omega
  have qcap : (tokenRunChanges s q i).card ≤ radius := by have gap := rank_split s q i qi;omega
  let L:=(Finset.Icc 0 i).filter (fun j => (tokenRunChanges s j i).card ≤ radius)
  have qin : q∈L := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,qi⟩,qcap⟩
  let lo:=localRunLeft s i radius
  have chosenL : lo∈L := Finset.min'_mem L ⟨_,qin⟩
  have left : lo ≤ q := Finset.min'_le L _ qin
  obtain ⟨loRange,loCap⟩ := Finset.mem_filter.mp chosenL
  have loi := (Finset.mem_Icc.mp loRange).2
  have leftEq : lo=q := by
    by_contra h
    have low := (before (s:=s) (i:=lo) (by omega) (tokenRunRank s i-radius)).mp (by change lo<q;omega)
    have gap := rank_split s lo i loi
    omega
  have im : i < m := (before valid _).mpr (by omega)
  have mlast : m ≤ s.length := begin_limit _ _
  have low : tokenRunRank s (m-1)<tokenRunRank s i+radius+1 := (before (s:=s) (i:=m-1) (by omega) _).mp (by change m-1 < m;omega)
  have lastcap : (tokenRunChanges s i (m-1)).card ≤ radius := by have gap:=rank_split s i (m-1) (by omega);omega
  let U:=(Finset.Icc i (max i (s.length-1))).filter (fun j => (tokenRunChanges s i j).card ≤ radius)
  have rin : m-1∈U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,lastcap⟩
  let hi:=localRunRight s i radius
  have high : m-1 ≤ hi := Finset.le_max' U _ rin
  have chosenR : hi∈U := Finset.max'_mem U ⟨_,rin⟩
  obtain ⟨hiRange,hiCap⟩ := Finset.mem_filter.mp chosenR
  obtain ⟨ihi,edge⟩ := Finset.mem_Icc.mp hiRange
  have fit : hi<s.length := by omega
  have gap := rank_split s i hi ihi
  have cap : hi < m := (before fit _).mpr (by omega)
  exact ⟨leftEq,by rw [limit_total];change hi+1=m;omega⟩

private abbrev vol (s : W) := (fragmentSpelling s).length
private theorem sorted_ends (s : W) : (layerRunEnds s).Pairwise (· < ·) := by
  induction s with
  | nil => simp [layerRunEnds]
  | cons x xs ih =>
    have inc : ((layerRunEnds xs).map (1+·)).Pairwise (· < ·) := by
      simpa only [List.pairwise_map,Nat.add_lt_add_iff_left] using ih
    rw [layerRunEnds]
    split
    · exact inc
    · apply List.pairwise_cons.mpr
      refine ⟨?_,inc⟩
      intro i im
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp im
      omega

private theorem all_ends (s : W) : tokenRunRank s s.length=(layerRunEnds s).length := by
  have sub : (layerRunEnds s).toFinset ⊆ Finset.Ico 0 s.length := by
    intro i hit
    exact Finset.mem_Ico.mpr ⟨by omega,((ends_spec _ _).mp (List.mem_toFinset.mp hit)).1⟩
  have no : (layerRunEnds s).Nodup := (sorted_ends s).imp (fun h => Nat.ne_of_lt h)
  simp only [tokenRunRank,tokenRunChanges,Finset.inter_eq_left.mpr sub,List.toFinset_card_of_nodup no]

private theorem at_end (s : W) (j : ℕ) (valid : j<(layerRunEnds s).length) :
    tokenRunBegin s (j+1)=(layerRunEnds s)[j]+1 := by
  let L:=layerRunEnds s
  let e:=L[j]
  have sorted := List.pairwise_iff_getElem.mp (sorted_ends s)
  have no : L.Nodup := (sorted_ends s).imp (fun h => Nat.ne_of_lt h)
  have eq : L.toFinset ∩ Finset.Ico 0 (e+1)=(L.take (j+1)).toFinset := by
    ext z
    constructor
    · intro old
      obtain ⟨zm,zh⟩ := Finset.mem_inter.mp old
      have hi := (Finset.mem_Ico.mp zh).2
      obtain ⟨i,iv,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp zm)
      have inJ : i ≤ j := by
        by_contra h
        have rev := sorted j i valid iv (by omega)
        change e < L[i] at rev
        omega
      have inside : i<(L.take (j+1)).length := by simp;omega
      exact List.mem_toFinset.mpr (by simpa only [List.getElem_take] using List.getElem_mem (l:=L.take (j+1)) inside)
    · intro item
      obtain ⟨i,iv,eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp item)
      have il : i<L.length := by simpa only [List.length_take] using (show i<L.length from by simp at iv;omega)
      have ij : i ≤ j := by simp at iv;omega
      have zval : L[i]=z := by simpa only [List.getElem_take] using eq
      refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (zval ▸ List.getElem_mem il),Finset.mem_Ico.mpr ⟨by omega,?_⟩⟩
      rcases ij.eq_or_lt with rfl|lt
      · change z<L[i]+1;omega
      · have less := sorted i j il valid lt
        change L[i]<e at less
        omega
  have rankE : tokenRunRank s (e+1)=j+1 := by
    change (L.toFinset ∩ Finset.Ico 0 (e+1)).card=_
    rw [eq,List.toFinset_card_of_nodup no.take,List.length_take]
    exact Nat.min_eq_left (show j+1 ≤ L.length from valid)
  have live : e<s.length := ((ends_spec _ _).mp (List.getElem_mem valid)).1
  have result : (Finset.range s.length).filter (fun i => tokenRunRank s i<j+1)=Finset.range (e+1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨_,ri⟩
      by_contra h
      have m := rank_mono s (show e+1 ≤ i by omega)
      omega
    · intro ie
      have h : e∈tokenRunChanges s i (e+1) := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem valid),Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
      have diff := Finset.card_pos.mpr ⟨_,h⟩
      have gap := rank_split s i (e+1) ie.le
      exact ⟨by omega,by omega⟩
  rw [tokenRunBegin,result,Finset.card_range]

private theorem scanned (s : W) (off : ℕ) :
    scanRunBoundaryWords off s=(layerRunEnds s).map (fun i => off+vol (s.take (i+1))) := by
  induction s generalizing off with
  | nil => rfl
  | cons x xs ih =>
    by_cases same : xs.head?=some x <;>
      simp only [scanRunBoundaryWords,layerRunEnds,same,if_true,if_false,ih,List.map_map,List.map_cons,
        Function.comp_def,Nat.add_comm 1,List.take_succ_cons,List.take_zero,vol,fragmentSpelling,List.flatMap_cons,
        List.flatMap_nil,List.length_append,List.length_nil,Nat.add_zero,Nat.add_assoc]

private theorem table_read (s : W) (j : ℕ) (low : j≤tokenRunRank s s.length) :
    (runBoundaryWords s)[j]?=some (vol (s.take (tokenRunBegin s j))) := by
  cases j with
  | zero => simp [runBoundaryWords,tokenRunBegin,vol,fragmentSpelling]
  | succ j =>
    rw [all_ends] at low
    have ok : j<(layerRunEnds s).length := by omega
    rw [runBoundaryWords,scanned,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_eq_getElem ok,at_end s j ok]
    simp

private def Frame {w : ℕ} (p : ℕ) (a b : Config w) : Prop :=
  b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
  ∀ i, i < p+4 ∨ p+8 ≤ i → b.mem i=a.mem i

private theorem refFrame {w p : ℕ} (c : Config w) : Frame p c c :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

private theorem transFrame {w p : ℕ} {a b d : Config w} (h : Frame p a b) (g : Frame p b d) : Frame p a d :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,
    fun i hi => (g.2.2.2 i hi).trans (h.2.2.2 i hi)⟩

private structure Seg {w : ℕ} (p : ℕ) (R : Program) (ω : ℕ → BitVec w) (a : Config w) (n : ℕ) (b : Config w) : Prop where
  last : run R ω a n = b
  ready : ∀ t < n, ¬IsCompleted R (run R ω a t)
  frame : ∀ t ≤ n, Frame p a (run R ω a t)

private theorem lastFrame {w p n : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : Seg p R ω a n b) : Frame p a b := by simpa only [h.last] using h.frame n (le_refl n)

private theorem addRun {w : ℕ} (R : Program) (ω : ℕ → BitVec w) (a : Config w) (t z : ℕ) :
    run R ω a (t+z) = run R ω (run R ω a t) z := by
  rw [Nat.add_comm t z,run,Function.iterate_add_apply]
  rfl

private theorem chain {w p n m : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Seg p R ω a n b) (g : Seg p R ω b m c) : Seg p R ω a (n+m) c := by
  refine ⟨by rw [addRun,h.last,g.last],?_,?_⟩
  · intro t ht
    by_cases e : t < n
    · exact h.ready _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      exact g.ready _ (by omega)
  · intro t ht
    by_cases e : t ≤ n
    · exact h.frame _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      exact transFrame (lastFrame h) (g.frame _ (by omega))

private def permitted (p : ℕ) : Instr → Prop
  | .one r | .add r _ _ | .sub r _ _ | .load r _ => p+4 ≤ r ∧ r < p+8
  | .bltz _ _ | .jmp _ => True
  | _ => False

private theorem atTick {w p : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b : Config w} {inst : Instr}
    (fetch : R[a.pc]?=some inst) (ok : permitted p inst) (move : step R ω a=b) :
    Seg p R ω a 1 b := by
  refine ⟨move,?_,?_⟩
  · intro t ht
    have e : t=0 := by omega
    subst t; change ¬ IsCompleted R a
    cases inst <;> simp_all [permitted,IsCompleted]
  · intro t ht
    interval_cases t
    · exact refFrame _
    · change Frame p a (step R ω a)
      have put (i : ℕ) (x : BitVec w) (hi : p+4 ≤ i ∧ i < p+8) : Frame p a (a.assign i x) := by
        refine ⟨rfl,rfl,rfl,?_⟩
        intro j hj
        have ne : j≠i := by omega
        simp [Config.assign,Function.update_of_ne ne]
      cases inst with
      | one _ | add _ _ _ | sub _ _ _ | load _ _ =>
        simp only [step,fetch]; exact put _ _ ok
      | bltz i l => simp only [step,fetch]; split <;> exact refFrame a
      | jmp _ => simp only [step,fetch]; exact refFrame a
      | _ => exact False.elim ok

private theorem difference_sign {w : ℕ} (a b : BitVec w) (h : a.msb = b.msb) :
    (a-b).msb = decide (a.toNat < b.toNat) := by
  cases w with
  | zero =>
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    simp [ha,hb]
  | succ n =>
    have ha := a.toNat_lt_twoPow_of_le (Nat.le_refl _)
    have hb := b.toNat_lt_twoPow_of_le (Nat.le_refl _)
    rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide] at h
    rw [BitVec.msb_eq_decide, decide_eq_decide]
    by_cases hlt : a.toNat < b.toNat
    · have hlt' : a < b := hlt
      rw [BitVec.toNat_sub_of_lt hlt']
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega
    · have hge : b ≤ a := by change b.toNat ≤ a.toNat; omega
      rw [BitVec.toNat_sub_of_le hge]
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega

private theorem natSign {w : ℕ} (a b : ℕ) (ha : a<2^(w-1)) (hb : b<2^(w-1)) :
    (BitVec.ofNat w a - BitVec.ofNat w b).msb = decide (a<b) := by
  have monot := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
  have ha' := lt_of_lt_of_le ha monot
  have hb' := lt_of_lt_of_le hb monot
  have aw : (BitVec.ofNat w a).toNat = a := Nat.mod_eq_of_lt ha'
  have bw : (BitVec.ofNat w b).toNat = b := Nat.mod_eq_of_lt hb'
  rw [difference_sign,aw,bw]
  simp only [BitVec.msb_eq_decide,aw,bw,decide_eq_decide]
  omega


private abbrev Box (p e done : ℕ) (R : Program) := ∀ j<16, R[e+j]?=(runContextProgram p e done)[j]?
private theorem value_at {w : ℕ} (a : ℕ) (h : a<2^w) : (BitVec.ofNat w a).toNat=a := Nat.mod_eq_of_lt h
private theorem native {w p e done : ℕ} (R : Program) (block : Box p e done R)
    (ω : ℕ → BitVec w) (c : Config w) (rank radius bound base lo hi : ℕ)
    (pc : c.pc=e) (h0 : c.mem (p+0)=BitVec.ofNat w rank) (h1 : c.mem (p+1)=BitVec.ofNat w radius)
    (h2 : c.mem (p+2)=BitVec.ofNat w bound) (h3 : c.mem (p+3)=BitVec.ofNat w base)
    (hL : c.mem (base+(rank-radius))=BitVec.ofNat w lo)
    (hR : c.mem (base+min bound (rank+radius+1))=BitVec.ofNat w hi)
    (live : rank ≤ bound) (safe : p+8 ≤ base) (room : base+bound<2^w)
    (sumFits : rank+radius+1<2^(w-1)) (boundFits : bound<2^(w-1)) :
    ∃ (d : Config w) (n : ℕ), n ≤ 16 ∧ Seg p R ω c n d ∧ d.pc=done ∧
      d.mem (p+5)=BitVec.ofNat w lo ∧ d.mem (p+6)=BitVec.ofNat w hi := by
  let v:=BitVec.ofNat w
  have cmpL := natSign (w:=w) rank radius (by omega) (by omega)
  have cmpR := natSign (w:=w) bound (rank+radius+1) boundFits sumFits
  have adL : base+(rank-radius)<2^w := by omega
  have adR : base+min bound (rank+radius+1)<2^w := by omega
  let c1 : Config w := {c.assign (p+4) (v 1) with pc:=(e+1)}
  have f1 : R[c.pc]?=some (.one (p+4)) := by rw [pc]; simpa [runContextProgram] using block 0 (by decide)
  have pulse1 : Seg p R ω c 1 c1 := by
    apply atTick f1 (by simp [permitted])
    simp only [step,f1]
    simp [c1,v,Config.assign,pc]
  have pc1 : c1.pc=(e+1) := rfl
  have seg1 : Seg p R ω c 1 c1 := pulse1
  have m1_4 : c1.mem (p+4)=v 1 := by simp [c1,Config.assign]
  have m1_0 : c1.mem (p+0)=v rank := by simpa [c1,Config.assign] using h0
  have m1_1 : c1.mem (p+1)=v radius := by simpa [c1,Config.assign] using h1
  let c2 : Config w := {c1.assign (p+5) ((v rank-v radius)) with pc:=(e+2)}
  have f2 : R[c1.pc]?=some (.sub (p+5) (p+0) (p+1)) := by rw [pc1]; simpa [runContextProgram] using block 1 (by decide)
  have eq2 : c1.mem (p+0)-c1.mem (p+1)=(v rank-v radius) := by
    rw [m1_0,m1_1]
  have pulse2 : Seg p R ω c1 1 c2 := by
    apply atTick f2 (by simp [permitted])
    simp only [step,f2,eq2]
    simp [c2,Config.assign,pc1,Nat.add_assoc]
  have pc2 : c2.pc=(e+2) := rfl
  have seg2 : Seg p R ω c 2 c2 := chain seg1 pulse2
  have m2_5 : c2.mem (p+5)=(v rank-v radius) := by simp [c2,Config.assign]
  by_cases clamp : rank<radius
  · have sign : (v rank-v radius).msb=true := by simpa [v,clamp] using cmpL
    let c3 : Config w := {c2 with pc:=(e+4)}
    have f3 : R[c2.pc]?=some (.bltz (p+5) (e+4)) := by rw [pc2]; simpa [runContextProgram] using block 2 (by decide)
    have pulse3 : Seg p R ω c2 1 c3 := by
      apply atTick f3 (by simp [permitted])
      simp only [step,f3,m2_5,sign]
      simp [c3]
    have pc3 : c3.pc=(e+4) := rfl
    have seg3 : Seg p R ω c 3 c3 := chain seg2 pulse3
    have m3_4 : c3.mem (p+4)=v 1 := by simpa [c3,c2,Config.assign] using m1_4
    let c4 : Config w := {c3.assign (p+5) (v (rank-radius)) with pc:=(e+5)}
    have f4 : R[c3.pc]?=some (.sub (p+5) (p+4) (p+4)) := by rw [pc3]; simpa [runContextProgram] using block 4 (by decide)
    have eq4 : c3.mem (p+4)-c3.mem (p+4)=v (rank-radius) := by
      rw [m3_4]
      simp [v,show rank-radius=0 by omega]
    have pulse4 : Seg p R ω c3 1 c4 := by
      apply atTick f4 (by simp [permitted])
      simp only [step,f4,eq4]
      simp [c4,Config.assign,pc3,Nat.add_assoc]
    have pc4 : c4.pc=(e+5) := rfl
    have seg4 : Seg p R ω c 4 c4 := chain seg3 pulse4
    have m4_5 : c4.mem (p+5)=v (rank-radius) := by simp [c4,Config.assign]
    have m4_3 : c4.mem (p+3)=v base := by simpa [c4,c3,c2,c1,Config.assign] using h3
    let c5 : Config w := {c4.assign (p+5) (v (base+(rank-radius))) with pc:=(e+6)}
    have f5 : R[c4.pc]?=some (.add (p+5) (p+3) (p+5)) := by rw [pc4]; simpa [runContextProgram] using block 5 (by decide)
    have eq5 : c4.mem (p+3)+c4.mem (p+5)=v (base+(rank-radius)) := by
      rw [m4_3,m4_5]
      exact BitVec.ofNat_add_ofNat _ _
    have pulse5 : Seg p R ω c4 1 c5 := by
      apply atTick f5 (by simp [permitted])
      simp only [step,f5,eq5]
      simp [c5,Config.assign,pc4,Nat.add_assoc]
    have pc5 : c5.pc=(e+6) := rfl
    have seg5 : Seg p R ω c 5 c5 := chain seg4 pulse5
    have m5_5 : c5.mem (p+5)=v (base+(rank-radius)) := by simp [c5,Config.assign]
    let c6 : Config w := {c5.assign (p+5) (v lo) with pc:=(e+7)}
    have f6 : R[c5.pc]?=some (.load (p+5) (p+5)) := by rw [pc5]; simpa [runContextProgram] using block 6 (by decide)
    have eq6 : c5.mem (c5.mem (p+5)).toNat=v lo := by
      rw [m5_5]
      rw [value_at _ adL]; exact ((lastFrame seg5).2.2.2 _ (Or.inr (by omega))).trans hL
    have pulse6 : Seg p R ω c5 1 c6 := by
      apply atTick f6 (by simp [permitted])
      simp only [step,f6,eq6]
      simp [c6,Config.assign,pc5,Nat.add_assoc]
    have pc6 : c6.pc=(e+7) := rfl
    have seg6 : Seg p R ω c 6 c6 := chain seg5 pulse6
    have m6_5 : c6.mem (p+5)=v lo := by simp [c6,Config.assign]
    have m6_0 : c6.mem (p+0)=v rank := by simpa [c6,c5,c4,c3,c2,c1,Config.assign] using h0
    have m6_1 : c6.mem (p+1)=v radius := by simpa [c6,c5,c4,c3,c2,c1,Config.assign] using h1
    let c7 : Config w := {c6.assign (p+6) (v (rank+radius)) with pc:=(e+8)}
    have f7 : R[c6.pc]?=some (.add (p+6) (p+0) (p+1)) := by rw [pc6]; simpa [runContextProgram] using block 7 (by decide)
    have eq7 : c6.mem (p+0)+c6.mem (p+1)=v (rank+radius) := by
      rw [m6_0,m6_1]
      exact BitVec.ofNat_add_ofNat _ _
    have pulse7 : Seg p R ω c6 1 c7 := by
      apply atTick f7 (by simp [permitted])
      simp only [step,f7,eq7]
      simp [c7,Config.assign,pc6,Nat.add_assoc]
    have pc7 : c7.pc=(e+8) := rfl
    have seg7 : Seg p R ω c 7 c7 := chain seg6 pulse7
    have m7_6 : c7.mem (p+6)=v (rank+radius) := by simp [c7,Config.assign]
    have m7_4 : c7.mem (p+4)=v 1 := by simpa [c7,c6,c5,c4,c3,c2,Config.assign] using m1_4
    let c8 : Config w := {c7.assign (p+6) (v (rank+radius+1)) with pc:=(e+9)}
    have f8 : R[c7.pc]?=some (.add (p+6) (p+6) (p+4)) := by rw [pc7]; simpa [runContextProgram] using block 8 (by decide)
    have eq8 : c7.mem (p+6)+c7.mem (p+4)=v (rank+radius+1) := by
      rw [m7_6,m7_4]
      exact BitVec.ofNat_add_ofNat _ _
    have pulse8 : Seg p R ω c7 1 c8 := by
      apply atTick f8 (by simp [permitted])
      simp only [step,f8,eq8]
      simp [c8,Config.assign,pc7,Nat.add_assoc]
    have pc8 : c8.pc=(e+9) := rfl
    have seg8 : Seg p R ω c 8 c8 := chain seg7 pulse8
    have m8_6 : c8.mem (p+6)=v (rank+radius+1) := by simp [c8,Config.assign]
    have m8_2 : c8.mem (p+2)=v bound := by simpa [c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h2
    let c9 : Config w := {c8.assign (p+7) ((v bound-v (rank+radius+1))) with pc:=(e+10)}
    have f9 : R[c8.pc]?=some (.sub (p+7) (p+2) (p+6)) := by rw [pc8]; simpa [runContextProgram] using block 9 (by decide)
    have eq9 : c8.mem (p+2)-c8.mem (p+6)=(v bound-v (rank+radius+1)) := by
      rw [m8_2,m8_6]
    have pulse9 : Seg p R ω c8 1 c9 := by
      apply atTick f9 (by simp [permitted])
      simp only [step,f9,eq9]
      simp [c9,Config.assign,pc8,Nat.add_assoc]
    have pc9 : c9.pc=(e+10) := rfl
    have seg9 : Seg p R ω c 9 c9 := chain seg8 pulse9
    have m9_7 : c9.mem (p+7)=(v bound-v (rank+radius+1)) := by simp [c9,Config.assign]
    by_cases wide : bound<rank+radius+1
    · have signR : (v bound-v (rank+radius+1)).msb=true := by simpa [v,wide] using cmpR
      let c10 : Config w := {c9 with pc:=(e+13)}
      have f10 : R[c9.pc]?=some (.bltz (p+7) (e+13)) := by rw [pc9]; simpa [runContextProgram] using block 10 (by decide)
      have pulse10 : Seg p R ω c9 1 c10 := by
        apply atTick f10 (by simp [permitted])
        simp only [step,f10,m9_7,signR]
        simp [c10]
      have pc10 : c10.pc=(e+13) := rfl
      have seg10 : Seg p R ω c 10 c10 := chain seg9 pulse10
      have m10_3 : c10.mem (p+3)=v base := by simpa [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h3
      have m10_2 : c10.mem (p+2)=v bound := by simpa [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h2
      let c11 : Config w := {c10.assign (p+6) (v (base+min bound (rank+radius+1))) with pc:=(e+14)}
      have f11 : R[c10.pc]?=some (.add (p+6) (p+3) (p+2)) := by rw [pc10]; simpa [runContextProgram] using block 13 (by decide)
      have eq11 : c10.mem (p+3)+c10.mem (p+2)=v (base+min bound (rank+radius+1)) := by
        rw [m10_3,m10_2]
        rw [Nat.min_eq_left (by omega : bound ≤ rank+radius+1)];exact BitVec.ofNat_add_ofNat _ _
      have pulse11 : Seg p R ω c10 1 c11 := by
        apply atTick f11 (by simp [permitted])
        simp only [step,f11,eq11]
        simp [c11,Config.assign,pc10,Nat.add_assoc]
      have pc11 : c11.pc=(e+14) := rfl
      have seg11 : Seg p R ω c 11 c11 := chain seg10 pulse11
      have m11_6 : c11.mem (p+6)=v (base+min bound (rank+radius+1)) := by simp [c11,Config.assign]
      let c12 : Config w := {c11.assign (p+6) (v hi) with pc:=(e+15)}
      have f12 : R[c11.pc]?=some (.load (p+6) (p+6)) := by rw [pc11]; simpa [runContextProgram] using block 14 (by decide)
      have eq12 : c11.mem (c11.mem (p+6)).toNat=v hi := by
        rw [m11_6]
        rw [value_at _ adR]; exact ((lastFrame seg11).2.2.2 _ (Or.inr (by omega))).trans hR
      have pulse12 : Seg p R ω c11 1 c12 := by
        apply atTick f12 (by simp [permitted])
        simp only [step,f12,eq12]
        simp [c12,Config.assign,pc11,Nat.add_assoc]
      have pc12 : c12.pc=(e+15) := rfl
      have seg12 : Seg p R ω c 12 c12 := chain seg11 pulse12
      have m12_6 : c12.mem (p+6)=v hi := by simp [c12,Config.assign]
      let c13 : Config w := {c12 with pc:=done}
      have f13 : R[c12.pc]?=some (.jmp done) := by rw [pc12]; simpa [runContextProgram] using block 15 (by decide)
      have pulse13 : Seg p R ω c12 1 c13 := by
        apply atTick f13 (by simp [permitted])
        simp only [step,f13]
        simp [c13]
      have pc13 : c13.pc=done := rfl
      have seg13 : Seg p R ω c 13 c13 := chain seg12 pulse13
      have m13_5 : c13.mem (p+5)=v lo := by simpa [c13,c12,c11,c10,c9,c8,c7,Config.assign] using m6_5
      have m13_6 : c13.mem (p+6)=v hi := by simpa [c13,Config.assign] using m12_6
      exact ⟨c13,13,by decide,seg13,pc13,m13_5,m13_6⟩
    · have signR : (v bound-v (rank+radius+1)).msb=false := by simpa [v,wide] using cmpR
      let c10 : Config w := {c9 with pc:=(e+11)}
      have f10 : R[c9.pc]?=some (.bltz (p+7) (e+13)) := by rw [pc9]; simpa [runContextProgram] using block 10 (by decide)
      have pulse10 : Seg p R ω c9 1 c10 := by
        apply atTick f10 (by simp [permitted])
        simp only [step,f10,m9_7,signR]
        simp [c10,pc9,Nat.add_assoc]
      have pc10 : c10.pc=(e+11) := rfl
      have seg10 : Seg p R ω c 10 c10 := chain seg9 pulse10
      have m10_3 : c10.mem (p+3)=v base := by simpa [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h3
      have m10_6 : c10.mem (p+6)=v (rank+radius+1) := by simpa [c10,c9,Config.assign] using m8_6
      let c11 : Config w := {c10.assign (p+6) (v (base+min bound (rank+radius+1))) with pc:=(e+12)}
      have f11 : R[c10.pc]?=some (.add (p+6) (p+3) (p+6)) := by rw [pc10]; simpa [runContextProgram] using block 11 (by decide)
      have eq11 : c10.mem (p+3)+c10.mem (p+6)=v (base+min bound (rank+radius+1)) := by
        rw [m10_3,m10_6]
        rw [Nat.min_eq_right (by omega : rank+radius+1 ≤ bound)];exact BitVec.ofNat_add_ofNat _ _
      have pulse11 : Seg p R ω c10 1 c11 := by
        apply atTick f11 (by simp [permitted])
        simp only [step,f11,eq11]
        simp [c11,Config.assign,pc10,Nat.add_assoc]
      have pc11 : c11.pc=(e+12) := rfl
      have seg11 : Seg p R ω c 11 c11 := chain seg10 pulse11
      have m11_6 : c11.mem (p+6)=v (base+min bound (rank+radius+1)) := by simp [c11,Config.assign]
      let c12 : Config w := {c11 with pc:=(e+14)}
      have f12 : R[c11.pc]?=some (.jmp (e+14)) := by rw [pc11]; simpa [runContextProgram] using block 12 (by decide)
      have pulse12 : Seg p R ω c11 1 c12 := by
        apply atTick f12 (by simp [permitted])
        simp only [step,f12]
        simp [c12]
      have pc12 : c12.pc=(e+14) := rfl
      have seg12 : Seg p R ω c 12 c12 := chain seg11 pulse12
      have m12_6 : c12.mem (p+6)=v (base+min bound (rank+radius+1)) := by simpa [c12,Config.assign] using m11_6
      let c13 : Config w := {c12.assign (p+6) (v hi) with pc:=(e+15)}
      have f13 : R[c12.pc]?=some (.load (p+6) (p+6)) := by rw [pc12]; simpa [runContextProgram] using block 14 (by decide)
      have eq13 : c12.mem (c12.mem (p+6)).toNat=v hi := by
        rw [m12_6]
        rw [value_at _ adR]; exact ((lastFrame seg12).2.2.2 _ (Or.inr (by omega))).trans hR
      have pulse13 : Seg p R ω c12 1 c13 := by
        apply atTick f13 (by simp [permitted])
        simp only [step,f13,eq13]
        simp [c13,Config.assign,pc12,Nat.add_assoc]
      have pc13 : c13.pc=(e+15) := rfl
      have seg13 : Seg p R ω c 13 c13 := chain seg12 pulse13
      have m13_6 : c13.mem (p+6)=v hi := by simp [c13,Config.assign]
      let c14 : Config w := {c13 with pc:=done}
      have f14 : R[c13.pc]?=some (.jmp done) := by rw [pc13]; simpa [runContextProgram] using block 15 (by decide)
      have pulse14 : Seg p R ω c13 1 c14 := by
        apply atTick f14 (by simp [permitted])
        simp only [step,f14]
        simp [c14]
      have pc14 : c14.pc=done := rfl
      have seg14 : Seg p R ω c 14 c14 := chain seg13 pulse14
      have m14_5 : c14.mem (p+5)=v lo := by simpa [c14,c13,c12,c11,c10,c9,c8,c7,Config.assign] using m6_5
      have m14_6 : c14.mem (p+6)=v hi := by simpa [c14,Config.assign] using m13_6
      exact ⟨c14,14,by decide,seg14,pc14,m14_5,m14_6⟩
  · have sign : (v rank-v radius).msb=false := by simpa [v,clamp] using cmpL
    let c3 : Config w := {c2 with pc:=(e+3)}
    have f3 : R[c2.pc]?=some (.bltz (p+5) (e+4)) := by rw [pc2]; simpa [runContextProgram] using block 2 (by decide)
    have pulse3 : Seg p R ω c2 1 c3 := by
      apply atTick f3 (by simp [permitted])
      simp only [step,f3,m2_5,sign]
      simp [c3,pc2,Nat.add_assoc]
    have pc3 : c3.pc=(e+3) := rfl
    have seg3 : Seg p R ω c 3 c3 := chain seg2 pulse3
    let c4 : Config w := {c3 with pc:=(e+5)}
    have f4 : R[c3.pc]?=some (.jmp (e+5)) := by rw [pc3]; simpa [runContextProgram] using block 3 (by decide)
    have pulse4 : Seg p R ω c3 1 c4 := by
      apply atTick f4 (by simp [permitted])
      simp only [step,f4]
      simp [c4]
    have pc4 : c4.pc=(e+5) := rfl
    have seg4 : Seg p R ω c 4 c4 := chain seg3 pulse4
    have subok : v rank-v radius=v (rank-radius) := by
      calc
        v rank-v radius=v ((rank-radius)+radius)-v radius := by rw [Nat.sub_add_cancel (by omega : radius ≤ rank)]
        _ = _ := by simp [v,BitVec.ofNat_add]
    have m4_3 : c4.mem (p+3)=v base := by simpa [c4,c3,c2,c1,Config.assign] using h3
    have m4_5 : c4.mem (p+5)=(v rank-v radius) := by simpa [c4,c3,Config.assign] using m2_5
    let c5 : Config w := {c4.assign (p+5) (v (base+(rank-radius))) with pc:=(e+6)}
    have f5 : R[c4.pc]?=some (.add (p+5) (p+3) (p+5)) := by rw [pc4]; simpa [runContextProgram] using block 5 (by decide)
    have eq5 : c4.mem (p+3)+c4.mem (p+5)=v (base+(rank-radius)) := by
      rw [m4_3,m4_5]
      rw [subok]; exact BitVec.ofNat_add_ofNat _ _
    have pulse5 : Seg p R ω c4 1 c5 := by
      apply atTick f5 (by simp [permitted])
      simp only [step,f5,eq5]
      simp [c5,Config.assign,pc4,Nat.add_assoc]
    have pc5 : c5.pc=(e+6) := rfl
    have seg5 : Seg p R ω c 5 c5 := chain seg4 pulse5
    have m5_5 : c5.mem (p+5)=v (base+(rank-radius)) := by simp [c5,Config.assign]
    let c6 : Config w := {c5.assign (p+5) (v lo) with pc:=(e+7)}
    have f6 : R[c5.pc]?=some (.load (p+5) (p+5)) := by rw [pc5]; simpa [runContextProgram] using block 6 (by decide)
    have eq6 : c5.mem (c5.mem (p+5)).toNat=v lo := by
      rw [m5_5]
      rw [value_at _ adL]; exact ((lastFrame seg5).2.2.2 _ (Or.inr (by omega))).trans hL
    have pulse6 : Seg p R ω c5 1 c6 := by
      apply atTick f6 (by simp [permitted])
      simp only [step,f6,eq6]
      simp [c6,Config.assign,pc5,Nat.add_assoc]
    have pc6 : c6.pc=(e+7) := rfl
    have seg6 : Seg p R ω c 6 c6 := chain seg5 pulse6
    have m6_5 : c6.mem (p+5)=v lo := by simp [c6,Config.assign]
    have m6_0 : c6.mem (p+0)=v rank := by simpa [c6,c5,c4,c3,c2,c1,Config.assign] using h0
    have m6_1 : c6.mem (p+1)=v radius := by simpa [c6,c5,c4,c3,c2,c1,Config.assign] using h1
    let c7 : Config w := {c6.assign (p+6) (v (rank+radius)) with pc:=(e+8)}
    have f7 : R[c6.pc]?=some (.add (p+6) (p+0) (p+1)) := by rw [pc6]; simpa [runContextProgram] using block 7 (by decide)
    have eq7 : c6.mem (p+0)+c6.mem (p+1)=v (rank+radius) := by
      rw [m6_0,m6_1]
      exact BitVec.ofNat_add_ofNat _ _
    have pulse7 : Seg p R ω c6 1 c7 := by
      apply atTick f7 (by simp [permitted])
      simp only [step,f7,eq7]
      simp [c7,Config.assign,pc6,Nat.add_assoc]
    have pc7 : c7.pc=(e+8) := rfl
    have seg7 : Seg p R ω c 7 c7 := chain seg6 pulse7
    have m7_6 : c7.mem (p+6)=v (rank+radius) := by simp [c7,Config.assign]
    have m7_4 : c7.mem (p+4)=v 1 := by simpa [c7,c6,c5,c4,c3,c2,Config.assign] using m1_4
    let c8 : Config w := {c7.assign (p+6) (v (rank+radius+1)) with pc:=(e+9)}
    have f8 : R[c7.pc]?=some (.add (p+6) (p+6) (p+4)) := by rw [pc7]; simpa [runContextProgram] using block 8 (by decide)
    have eq8 : c7.mem (p+6)+c7.mem (p+4)=v (rank+radius+1) := by
      rw [m7_6,m7_4]
      exact BitVec.ofNat_add_ofNat _ _
    have pulse8 : Seg p R ω c7 1 c8 := by
      apply atTick f8 (by simp [permitted])
      simp only [step,f8,eq8]
      simp [c8,Config.assign,pc7,Nat.add_assoc]
    have pc8 : c8.pc=(e+9) := rfl
    have seg8 : Seg p R ω c 8 c8 := chain seg7 pulse8
    have m8_6 : c8.mem (p+6)=v (rank+radius+1) := by simp [c8,Config.assign]
    have m8_2 : c8.mem (p+2)=v bound := by simpa [c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h2
    let c9 : Config w := {c8.assign (p+7) ((v bound-v (rank+radius+1))) with pc:=(e+10)}
    have f9 : R[c8.pc]?=some (.sub (p+7) (p+2) (p+6)) := by rw [pc8]; simpa [runContextProgram] using block 9 (by decide)
    have eq9 : c8.mem (p+2)-c8.mem (p+6)=(v bound-v (rank+radius+1)) := by
      rw [m8_2,m8_6]
    have pulse9 : Seg p R ω c8 1 c9 := by
      apply atTick f9 (by simp [permitted])
      simp only [step,f9,eq9]
      simp [c9,Config.assign,pc8,Nat.add_assoc]
    have pc9 : c9.pc=(e+10) := rfl
    have seg9 : Seg p R ω c 9 c9 := chain seg8 pulse9
    have m9_7 : c9.mem (p+7)=(v bound-v (rank+radius+1)) := by simp [c9,Config.assign]
    by_cases wide : bound<rank+radius+1
    · have signR : (v bound-v (rank+radius+1)).msb=true := by simpa [v,wide] using cmpR
      let c10 : Config w := {c9 with pc:=(e+13)}
      have f10 : R[c9.pc]?=some (.bltz (p+7) (e+13)) := by rw [pc9]; simpa [runContextProgram] using block 10 (by decide)
      have pulse10 : Seg p R ω c9 1 c10 := by
        apply atTick f10 (by simp [permitted])
        simp only [step,f10,m9_7,signR]
        simp [c10]
      have pc10 : c10.pc=(e+13) := rfl
      have seg10 : Seg p R ω c 10 c10 := chain seg9 pulse10
      have m10_3 : c10.mem (p+3)=v base := by simpa [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h3
      have m10_2 : c10.mem (p+2)=v bound := by simpa [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h2
      let c11 : Config w := {c10.assign (p+6) (v (base+min bound (rank+radius+1))) with pc:=(e+14)}
      have f11 : R[c10.pc]?=some (.add (p+6) (p+3) (p+2)) := by rw [pc10]; simpa [runContextProgram] using block 13 (by decide)
      have eq11 : c10.mem (p+3)+c10.mem (p+2)=v (base+min bound (rank+radius+1)) := by
        rw [m10_3,m10_2]
        rw [Nat.min_eq_left (by omega : bound ≤ rank+radius+1)];exact BitVec.ofNat_add_ofNat _ _
      have pulse11 : Seg p R ω c10 1 c11 := by
        apply atTick f11 (by simp [permitted])
        simp only [step,f11,eq11]
        simp [c11,Config.assign,pc10,Nat.add_assoc]
      have pc11 : c11.pc=(e+14) := rfl
      have seg11 : Seg p R ω c 11 c11 := chain seg10 pulse11
      have m11_6 : c11.mem (p+6)=v (base+min bound (rank+radius+1)) := by simp [c11,Config.assign]
      let c12 : Config w := {c11.assign (p+6) (v hi) with pc:=(e+15)}
      have f12 : R[c11.pc]?=some (.load (p+6) (p+6)) := by rw [pc11]; simpa [runContextProgram] using block 14 (by decide)
      have eq12 : c11.mem (c11.mem (p+6)).toNat=v hi := by
        rw [m11_6]
        rw [value_at _ adR]; exact ((lastFrame seg11).2.2.2 _ (Or.inr (by omega))).trans hR
      have pulse12 : Seg p R ω c11 1 c12 := by
        apply atTick f12 (by simp [permitted])
        simp only [step,f12,eq12]
        simp [c12,Config.assign,pc11,Nat.add_assoc]
      have pc12 : c12.pc=(e+15) := rfl
      have seg12 : Seg p R ω c 12 c12 := chain seg11 pulse12
      have m12_6 : c12.mem (p+6)=v hi := by simp [c12,Config.assign]
      let c13 : Config w := {c12 with pc:=done}
      have f13 : R[c12.pc]?=some (.jmp done) := by rw [pc12]; simpa [runContextProgram] using block 15 (by decide)
      have pulse13 : Seg p R ω c12 1 c13 := by
        apply atTick f13 (by simp [permitted])
        simp only [step,f13]
        simp [c13]
      have pc13 : c13.pc=done := rfl
      have seg13 : Seg p R ω c 13 c13 := chain seg12 pulse13
      have m13_5 : c13.mem (p+5)=v lo := by simpa [c13,c12,c11,c10,c9,c8,c7,Config.assign] using m6_5
      have m13_6 : c13.mem (p+6)=v hi := by simpa [c13,Config.assign] using m12_6
      exact ⟨c13,13,by decide,seg13,pc13,m13_5,m13_6⟩
    · have signR : (v bound-v (rank+radius+1)).msb=false := by simpa [v,wide] using cmpR
      let c10 : Config w := {c9 with pc:=(e+11)}
      have f10 : R[c9.pc]?=some (.bltz (p+7) (e+13)) := by rw [pc9]; simpa [runContextProgram] using block 10 (by decide)
      have pulse10 : Seg p R ω c9 1 c10 := by
        apply atTick f10 (by simp [permitted])
        simp only [step,f10,m9_7,signR]
        simp [c10,pc9,Nat.add_assoc]
      have pc10 : c10.pc=(e+11) := rfl
      have seg10 : Seg p R ω c 10 c10 := chain seg9 pulse10
      have m10_3 : c10.mem (p+3)=v base := by simpa [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,Config.assign] using h3
      have m10_6 : c10.mem (p+6)=v (rank+radius+1) := by simpa [c10,c9,Config.assign] using m8_6
      let c11 : Config w := {c10.assign (p+6) (v (base+min bound (rank+radius+1))) with pc:=(e+12)}
      have f11 : R[c10.pc]?=some (.add (p+6) (p+3) (p+6)) := by rw [pc10]; simpa [runContextProgram] using block 11 (by decide)
      have eq11 : c10.mem (p+3)+c10.mem (p+6)=v (base+min bound (rank+radius+1)) := by
        rw [m10_3,m10_6]
        rw [Nat.min_eq_right (by omega : rank+radius+1 ≤ bound)];exact BitVec.ofNat_add_ofNat _ _
      have pulse11 : Seg p R ω c10 1 c11 := by
        apply atTick f11 (by simp [permitted])
        simp only [step,f11,eq11]
        simp [c11,Config.assign,pc10,Nat.add_assoc]
      have pc11 : c11.pc=(e+12) := rfl
      have seg11 : Seg p R ω c 11 c11 := chain seg10 pulse11
      have m11_6 : c11.mem (p+6)=v (base+min bound (rank+radius+1)) := by simp [c11,Config.assign]
      let c12 : Config w := {c11 with pc:=(e+14)}
      have f12 : R[c11.pc]?=some (.jmp (e+14)) := by rw [pc11]; simpa [runContextProgram] using block 12 (by decide)
      have pulse12 : Seg p R ω c11 1 c12 := by
        apply atTick f12 (by simp [permitted])
        simp only [step,f12]
        simp [c12]
      have pc12 : c12.pc=(e+14) := rfl
      have seg12 : Seg p R ω c 12 c12 := chain seg11 pulse12
      have m12_6 : c12.mem (p+6)=v (base+min bound (rank+radius+1)) := by simpa [c12,Config.assign] using m11_6
      let c13 : Config w := {c12.assign (p+6) (v hi) with pc:=(e+15)}
      have f13 : R[c12.pc]?=some (.load (p+6) (p+6)) := by rw [pc12]; simpa [runContextProgram] using block 14 (by decide)
      have eq13 : c12.mem (c12.mem (p+6)).toNat=v hi := by
        rw [m12_6]
        rw [value_at _ adR]; exact ((lastFrame seg12).2.2.2 _ (Or.inr (by omega))).trans hR
      have pulse13 : Seg p R ω c12 1 c13 := by
        apply atTick f13 (by simp [permitted])
        simp only [step,f13,eq13]
        simp [c13,Config.assign,pc12,Nat.add_assoc]
      have pc13 : c13.pc=(e+15) := rfl
      have seg13 : Seg p R ω c 13 c13 := chain seg12 pulse13
      have m13_6 : c13.mem (p+6)=v hi := by simp [c13,Config.assign]
      let c14 : Config w := {c13 with pc:=done}
      have f14 : R[c13.pc]?=some (.jmp done) := by rw [pc13]; simpa [runContextProgram] using block 15 (by decide)
      have pulse14 : Seg p R ω c13 1 c14 := by
        apply atTick f14 (by simp [permitted])
        simp only [step,f14]
        simp [c14]
      have pc14 : c14.pc=done := rfl
      have seg14 : Seg p R ω c 14 c14 := chain seg13 pulse14
      have m14_5 : c14.mem (p+5)=v lo := by simpa [c14,c13,c12,c11,c10,c9,c8,c7,Config.assign] using m6_5
      have m14_6 : c14.mem (p+6)=v hi := by simpa [c14,Config.assign] using m13_6
      exact ⟨c14,14,by decide,seg14,pc14,m14_5,m14_6⟩

private theorem text_cap (s : W) (a : ℕ) : vol (s.take a) ≤ vol s := by
  have eq := congrArg (fun w : W => vol w) (List.take_append_drop a s)
  change (fragmentSpelling (s.take a++s.drop a)).length=_ at eq
  simp only [fragmentSpelling,List.flatMap_append,List.length_append] at eq
  change (List.flatMap ParseSymbol.spell (s.take a)).length+(List.flatMap ParseSymbol.spell (s.drop a)).length=(List.flatMap ParseSymbol.spell s).length at eq
  change (List.flatMap ParseSymbol.spell (s.take a)).length ≤ (List.flatMap ParseSymbol.spell s).length
  omega

theorem solution (s : List ParseSymbol) :
    (runBoundaryWords s).length=tokenRunRank s s.length+1 ∧
    (∀ j ≤ tokenRunRank s s.length, (runBoundaryWords s)[j]?=some (fragmentSpelling (s.take (tokenRunBegin s j))).length) ∧
    ∀ (i radius w reg entry done base : ℕ) (R : DynBrooks.Program) (ω : ℕ → BitVec w) (c : DynBrooks.Config w),
      i<s.length → c.pc=entry → (∀ j<16, R[entry+j]?=(runContextProgram reg entry done)[j]?) →
      c.mem (reg+0)=BitVec.ofNat w (tokenRunRank s i) → c.mem (reg+1)=BitVec.ofNat w radius →
      c.mem (reg+2)=BitVec.ofNat w (tokenRunRank s s.length) → c.mem (reg+3)=BitVec.ofNat w base →
      (∀ j < (runBoundaryWords s).length, c.mem (base+j)=BitVec.ofNat w ((runBoundaryWords s)[j]?.getD 0)) →
      reg+8 ≤ base → base+tokenRunRank s s.length < 2^w → (fragmentSpelling s).length < 2^w →
      tokenRunRank s i+radius+1 < 2^(w-1) → tokenRunRank s s.length < 2^(w-1) →
      ∃ (n : ℕ), n ≤ 16 ∧
        let d:=DynBrooks.run R ω c n
        d.pc=done ∧ (∀ t<n, ¬DynBrooks.IsCompleted R (DynBrooks.run R ω c t)) ∧
        (d.mem (reg+5)).toNat=(fragmentSpelling (s.take (localRunLeft s i radius))).length ∧
        (d.mem (reg+6)).toNat=(fragmentSpelling (s.take (localRunRight s i radius+1))).length ∧
        let center:=(fragmentSpelling (s.take (i+1))).length
        (frag (fragmentSpelling s) (d.mem (reg+5)).toNat center,
          frag (fragmentSpelling s) center (d.mem (reg+6)).toNat)=runAnchorWords s i radius ∧
        ∀ t ≤ n, let b:=DynBrooks.run R ω c t
          b.input=c.input ∧ b.output=c.output ∧ b.coinPos=c.coinPos ∧
          ∀ j, j<reg+4 ∨ reg+8 ≤ j → b.mem j=c.mem j := by
  have count : (runBoundaryWords s).length=tokenRunRank s s.length+1 := by rw [runBoundaryWords,scanned,all_ends];simp
  refine ⟨count,table_read s,?_⟩
  intro i radius w reg entry done base R ω c valid pc block h0 h1 h2 h3 stored safe room words sumFits boundFits
  have fits := rank_real valid
  let left:=tokenRunRank s i-radius
  let right:=min (tokenRunRank s s.length) (tokenRunRank s i+radius+1)
  have readAt (j : ℕ) (le : j ≤ tokenRunRank s s.length) :
      c.mem (base+j)=BitVec.ofNat w (vol (s.take (tokenRunBegin s j))) := by
    rw [stored j (by omega),table_read s j le];rfl
  have lr := limits s i radius valid
  obtain ⟨d,n,bound,seg,finish,lret,rret⟩ := native R block ω c (tokenRunRank s i) radius (tokenRunRank s s.length) base
    (vol (s.take (tokenRunBegin s left))) (vol (s.take (tokenRunBegin s right))) pc h0 h1 h2 h3
    (readAt left (by dsimp [left];omega)) (readAt right (Nat.min_le_left _ _)) fits.le safe room sumFits boundFits
  have low : (d.mem (reg+5)).toNat=vol (s.take (localRunLeft s i radius)) := by
    rw [lret,value_at _ ((text_cap _ _).trans_lt words),lr.1]
  have high : (d.mem (reg+6)).toNat=vol (s.take (localRunRight s i radius+1)) := by
    rw [rret,value_at _ ((text_cap _ _).trans_lt words),lr.2]
  refine ⟨n,bound,?_⟩
  dsimp only
  rw [seg.last]
  exact ⟨finish,seg.ready,low,high,by simp only [low,high,runAnchorWords,vol],seg.frame⟩
