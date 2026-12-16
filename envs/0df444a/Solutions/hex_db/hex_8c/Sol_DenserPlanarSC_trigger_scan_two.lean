-- Prove2me | solution 1 for DenserPlanarSC.trigger_scan_two
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T07:46:29.06135+00:00
-- url     : https://prove2.me/submissions/6c2017c3-216d-48ba-85e4-349f665c6442

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000
private abbrev W (n : ℕ) := Fin n → Bool
variable {w n : ℕ}
private abbrev Circ (w : ℕ) := List (RGate w)
@[simp] private lemma countApp (C D : Circ w) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  simp [toffoliCount]
private lemma chain {C D : Circ w} {s t u : W w} (h : evalCircuit C s = some t)
    (g : evalCircuit D t = some u) : evalCircuit (C ++ D) s = some u := by
  unfold evalCircuit at *
  rw [List.foldl_append,h,g]

@[simp] private lemma xorAt (s : W w) (i : Fin w) (b : Bool) :
    xorWire s i b i = (s i ^^ b) := by simp [xorWire]
private lemma xorAway (s : W w) {i j : Fin w} (b : Bool) (h : j ≠ i) :
    xorWire s i b j = s j := Function.update_of_ne h _ _

private def dat (a : ℕ) (i : Fin n) : Fin (n+a+0) := (i.castAdd a).castAdd 0
private def anc (d : ℕ) {a : ℕ} (j : Fin a) : Fin (d+a+0) := (Fin.natAdd d j).castAdd 0

variable {a d : ℕ}
private lemma datInj (a : ℕ) : Function.Injective (dat (n := n) a) := by
  intro i j he
  have H := congrArg Fin.val he
  exact Fin.ext H
private lemma ancInj (d : ℕ) : Function.Injective (anc (a := a) d) := by
  intro i j he
  apply Fin.ext
  simpa [anc] using congrArg Fin.val he
private lemma different (i : Fin d) (j : Fin a) : dat a i ≠ anc d j := by
  intro he
  have h := congrArg Fin.val he
  simp [dat,anc] at h
  omega

private def start (a : ℕ) (v : W d) (δ : W 0) :=
  layout v (fun _ : Fin a => false) δ
@[simp] private lemma getData (a : ℕ) (v : W d) (δ : W 0) (i : Fin d) :
    start a v δ (dat a i) = v i := by
  simp only [start,layout,dat,Fin.append_left]
@[simp] private lemma getAnc (v : W d) (δ : W 0) (i : Fin a) :
    start a v δ (anc d i) = false := by
  simp only [start,layout,anc,Fin.append_left,Fin.append_right]
private lemma finishState (v : W d) (δ : W 0) (s : W (d+a+0))
    (hd : ∀ i, s (dat a i) = v i) (ha : ∀ j : Fin a, s (anc d j) = false) :
    s = start a v δ := by
  funext j
  refine Fin.addCases (m := d+a) (n := 0) (fun i => ?_) (fun z => Fin.elim0 z) j
  cases i using Fin.addCases with
  | left i => exact (hd i).trans (getData a v δ i).symm
  | right i => exact (ha i).trans (getAnc v δ i).symm

private def dest : RGate w → Fin w
  | .not t | .cnot _ t | .toffoli _ _ t | .andUncompute _ _ t => t

private def Avoid (e : Fin w) (C : Circ w) := ∀ g ∈ C, dest g ≠ e
private lemma cat {e : Fin w} {C D : Circ w} (hc : Avoid e C) (hd : Avoid e D) :
    Avoid e (C ++ D) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hc g) (hd g)

private def gateOR (a b p : Fin w) : Circ w := [.cnot a p,.cnot b p,.toffoli a b p]
private lemma runOR {a b p : Fin w} (ab : a ≠ b) (ap : a ≠ p) (bp : b ≠ p) (s : W w) :
    evalCircuit (gateOR a b p) s = some (xorWire s p (s a || s b)) := by
  simp [evalCircuit,gateOR,RGate.apply,ab,ap,bp,xorWire]
  cases s a <;> cases s b <;> simp
private lemma noOR {a b p e : Fin w} (h : p ≠ e) : Avoid e (gateOR a b p) := by
  simp [Avoid,gateOR,dest,h]

private lemma undoXor (s : W w) (p t : Fin w) (h : p ≠ t) (b v : Bool) :
    xorWire (xorWire (xorWire s p b) t v) p b = xorWire s t v := by
  funext j
  by_cases hj : j = p
  · subst j; rw [xorAt,xorAway _ _ h,xorAt,xorAway _ _ h]; simp
  · rw [xorAway _ _ hj]
    simp [xorWire,Function.update_apply,hj,Ne.symm h]

private lemma undoOR {a b p t : Fin w} (ab : a ≠ b) (ap : a ≠ p) (bp : b ≠ p)
    (at' : a ≠ t) (bt : b ≠ t) (pt : p ≠ t) (s : W w) (v : Bool) :
    evalCircuit (gateOR a b p) (xorWire (xorWire s p (s a || s b)) t v) =
    some (xorWire s t v) := by
  rw [runOR ab ap bp,xorAway _ _ at',xorAway _ _ bt,xorAway _ _ ap,xorAway _ _ bp,undoXor _ _ _ pt]

private def Ready (xs : List (Fin w)) (p q e : Fin w) : Prop :=
  xs.Nodup ∧ p ∉ xs ∧ q ∉ xs ∧ e ∉ xs ∧ p ≠ q ∧ p ≠ e ∧ q ≠ e
private def Result (xs : List (Fin w)) (p q e : Fin w) (C D : Circ w) :=
  Avoid e C ∧ Avoid e D ∧ toffoliCount C ≤ xs.length - 1 ∧ toffoliCount D ≤ xs.length - 1 ∧
  ∀ s : W w, ∃ u : W w, evalCircuit C s = some u ∧
    (s p = false → s q = false → u p = xs.any s) ∧
    ∀ t, t ∉ xs → t ≠ p → t ≠ q →
      u t = s t ∧ ∀ b, evalCircuit D (xorWire u t b) = some (xorWire s t b)

private lemma makeOR (xs : List (Fin w)) (p q e : Fin w) (h : Ready xs p q e) :
    ∃ C D, Result xs p q e C D := by
  obtain ⟨hn,hp,hq,he,pq,pe,qe⟩ := h
  match heq : xs with
  | [] =>
    refine ⟨[],[],by simp [Avoid],by simp [Avoid],le_rfl,le_rfl,fun s =>
      ⟨s,rfl,by intro h _; exact h,fun _ _ _ _ => ⟨rfl,fun _ => rfl⟩⟩⟩
  | [a] =>
    have ap : a ≠ p := by simp at hp; exact Ne.symm hp
    have hc : Avoid e [.cnot a p] := by simp [Avoid,dest,pe]
    have run (s : W w) : evalCircuit [.cnot a p] s = some (xorWire s p (s a)) := by
      simp [evalCircuit,RGate.apply,ap]
    refine ⟨_,_,hc,hc,le_rfl,le_rfl,fun s => ⟨_,run s,by intro h _; simp [h],?_⟩⟩
    intro t ht tp _
    have hat : a ≠ t := by simp at ht; exact Ne.symm ht
    refine ⟨xorAway _ _ tp,fun v => ?_⟩
    rw [run,xorAway _ _ hat,xorAway _ _ ap,undoXor _ _ _ (Ne.symm tp)]
  | [a,b] =>
    simp at hn hp
    have ap := Ne.symm hp.1
    have bp := Ne.symm hp.2
    refine ⟨gateOR a b p,gateOR a b p,noOR pe,noOR pe,le_rfl,le_rfl,fun s =>
      ⟨_,runOR hn ap bp s,by intro h _; simp [h],?_⟩⟩
    intro t ht tp _
    simp at ht
    exact ⟨xorAway _ _ tp,undoOR hn ap bp (Ne.symm ht.1) (Ne.symm ht.2) (Ne.symm tp) s⟩
  | a::b::c::ys =>
    let zs := c::ys
    have hh : a ≠ b ∧ a ∉ zs ∧ b ∉ zs ∧ zs.Nodup := by
      simp only [List.nodup_cons,List.mem_cons,not_or] at hn
      simp only [zs,List.mem_cons,not_or,List.nodup_cons]
      tauto
    have ev (i : Fin w) (hi : i ∉ a::b::c::ys) : i ≠ a ∧ i ≠ b ∧ i ∉ zs := by
      simp only [List.mem_cons,not_or] at hi
      exact ⟨hi.1,hi.2.1,by simpa [zs] using hi.2.2⟩
    obtain ⟨pa,pb,pz⟩ := ev p hp
    obtain ⟨qa,qb,qz⟩ := ev q hq
    obtain ⟨ea,eb,ez⟩ := ev e he
    obtain ⟨ab,az,bz,nz⟩ := hh
    obtain ⟨C,D,hc,hd,tc,td,run⟩ := makeOR zs a b e
      ⟨nz,az,bz,ez,ab,Ne.symm ea,Ne.symm eb⟩
    refine ⟨(gateOR a b q ++ C) ++ gateOR q a p, (gateOR q a p ++ D) ++ gateOR a b q,
      cat (cat (noOR qe) hc) (noOR pe),cat (cat (noOR pe) hd) (noOR qe),?_,?_,?_⟩
    · have cost (i j k : Fin w) : toffoliCount (gateOR i j k) = 1 := rfl
      simp [cost]; simp [zs] at tc; omega
    · have cost (i j k : Fin w) : toffoliCount (gateOR i j k) = 1 := rfl
      simp [cost]; simp [zs] at td; omega
    intro s
    let v := xorWire s q (s a || s b)
    obtain ⟨u,hu,hit,off⟩ := run v
    have uq := (off q qz qa qb).1
    have up := (off p pz pa pb).1
    refine ⟨_,chain (chain (runOR ab (Ne.symm qa) (Ne.symm qb) s) hu)
      (runOR qa (Ne.symm pq) (Ne.symm pa) u),?_,?_⟩
    · intro sp sq
      have hx : zs.any v = zs.any s := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        apply exists_congr
        intro i
        by_cases hi : i ∈ zs
        · rw [show v i = s i from xorAway s _ (fun h => qz (h ▸ hi))]
        · simp [hi]
      have hq' : u q = (s a || s b) := by rw [uq]; simp [v,sq]
      have hp' : u p = false := by rw [up]; exact (xorAway _ _ pq).trans sp
      rw [xorAt,hq',hp']
      by_cases h : (s a || s b) = true
      · simp only [List.any_cons,← Bool.or_assoc,h]; simp
      have ha : s a = false := by cases ha : s a; rfl; simp [ha] at h
      have hb : s b = false := by cases hb : s b; rfl; simp [hb] at h
      rw [hit ((xorAway s _ (Ne.symm qa)).trans ha) ((xorAway s _ (Ne.symm qb)).trans hb),hx]
      simp [ha,hb,zs]
    · intro t ht tp tq
      obtain ⟨ta,tb,tz⟩ := ev t ht
      obtain ⟨ut,back⟩ := off t tz ta tb
      refine ⟨(xorAway _ _ tp).trans (ut.trans (xorAway _ _ tq)),fun r => ?_⟩
      exact chain (chain (undoOR qa (Ne.symm pq) (Ne.symm pa) (Ne.symm tq)
        (Ne.symm ta) (Ne.symm tp) u r) (back r))
        (undoOR ab (Ne.symm qa) (Ne.symm qb) (Ne.symm ta) (Ne.symm tb) (Ne.symm tq) s r)
termination_by xs.length
decreasing_by simp [heq]

private lemma selfXor (s : W w) (i : Fin w) (b : Bool) :
    xorWire (xorWire s i b) i b = s := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · rw [xorAway _ _ h,xorAway _ _ h]
private lemma gated {a b t : Fin w} (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (s : W w) :
    evalCircuit [.toffoli a b t] s = some (xorWire s t (s a && s b)) := by
  simp [evalCircuit,RGate.apply,ab,at',bt]
private lemma undoAnd {a b p t : Fin w} (ab : a ≠ b) (ap : a ≠ p) (bp : b ≠ p)
    (at' : a ≠ t) (bt : b ≠ t) (pt : p ≠ t) (s : W w) (v : Bool) :
    evalCircuit [.toffoli a b p] (xorWire (xorWire s p (s a && s b)) t v) =
    some (xorWire s t v) := by
  rw [gated ab ap bp,xorAway _ _ at',xorAway _ _ bt,xorAway _ _ ap,xorAway _ _ bp,undoXor _ _ _ pt]

private lemma gateInv (g : RGate w) (s u : W w) (h : g.apply s = some u) :
    (match g with
      | .andUncompute a b t => RGate.toffoli a b t
      | f => f).apply u = some s := by
  cases g with
  | not t =>
    simp [RGate.apply] at h
    subst u; exact congrArg some (selfXor _ _ _)
  | cnot a t =>
    simp only [RGate.apply] at h
    split at h
    · next hat =>
        cases h
        simp [RGate.apply,hat,xorAway _ _ hat,selfXor]
    · contradiction
  | toffoli a b t =>
    simp only [RGate.apply] at h
    split at h
    · next cond =>
        obtain ⟨ab,at',bt⟩ := cond
        cases h
        simp [RGate.apply,ab,at',bt,xorAway _ _ at',xorAway _ _ bt,selfXor]
    · contradiction
  | andUncompute a b t =>
    simp only [RGate.apply] at h
    split at h
    · next cond =>
        obtain ⟨ab,at',bt,ht⟩ := cond
        cases h
        simp [RGate.apply,ab,at',bt,xorWire,← ht]
    · contradiction

private lemma uniqueInput (C : Circ w) {s v u : W w}
    (hs : evalCircuit C s = some u) (hv : evalCircuit C v = some u) : s = v := by
  induction C generalizing s v with
  | nil => exact Option.some.inj (hs.trans hv.symm)
  | cons g C ih =>
    have noneRun (L : Circ w) :
        L.foldl (fun r g => r.bind g.apply) (none : Option (W w)) = none := by
      induction L with
      | nil => rfl
      | cons g L h => exact h
    simp only [evalCircuit,List.foldl_cons,Option.bind_some] at hs hv
    cases h : g.apply s with
    | none => rw [h,noneRun] at hs; contradiction
    | some x =>
      cases k : g.apply v with
      | none => rw [k,noneRun] at hv; contradiction
      | some y =>
        rw [h] at hs
        rw [k] at hv
        have eq : x = y := ih hs hv
        subst y
        exact Option.some.inj ((gateInv g s x h).symm.trans (gateInv g v x k))

private lemma orDirty {e a b d t : Fin w} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ed : e ≠ d) (et : e ≠ t) (dt : d ≠ t) (at' : a ≠ t) (bt : b ≠ t) (s : W w) :
    evalCircuit (((gateOR a b d ++ [.toffoli e d t]) ++ gateOR a b d) ++ [.toffoli e d t]) s =
      some (xorWire s t (s e && (s a || s b))) := by
  have h := gated ed et dt (xorWire s d (s a || s b))
  rw [xorAt,xorAway _ _ ed] at h
  have H := chain (chain (chain (runOR ab ad bd s) h)
    (undoOR ab ad bd at' bt dt s _)) (gated ed et dt _)
  rw [H,xorAway _ _ et,xorAway _ _ dt]
  simp [xorWire]
  cases s e <;> cases s d <;> simp

private def Extra (zs : List (Fin w)) (p q A B : Fin w) :=
  A ∉ zs ∧ B ∉ zs ∧ A ≠ B ∧ A ≠ p ∧ A ≠ q ∧ B ≠ p ∧ B ≠ q

private lemma makeTail (A B : Fin w) (xs : List (Fin w)) (p q e : Fin w)
    (h : Ready xs p q e) (extra : Extra xs p q A B) :
    ∃ C D : Circ w, Avoid e C ∧ Avoid e D ∧
    toffoliCount C ≤ xs.length + 1 ∧ toffoliCount D ≤ xs.length + 1 ∧
    ∀ s : W w, ∃ u : W w, evalCircuit C s = some u ∧
      (s p = false → s q = false → u p = (xs.any s || (s A && s B))) ∧
      ∀ t, t ∉ xs → t ≠ p → t ≠ q → t ≠ A → t ≠ B →
        u t = s t ∧ ∀ b, evalCircuit D (xorWire u t b) = some (xorWire s t b) := by
  obtain ⟨hn,hp,hq,he,pq,pe,qe⟩ := h
  obtain ⟨Ax,Bx,AB,Ap,Aq,Bp,Bq⟩ := extra
  match heq : xs with
  | [] =>
    have hc : Avoid e [.toffoli A B p] := by simp [Avoid,dest,pe]
    refine ⟨_,_,hc,hc,le_rfl,le_rfl,fun s => ⟨_,gated AB Ap Bp s,by intro h _; simp [h],?_⟩⟩
    intro t _ tp _ tA tB
    exact ⟨xorAway _ _ tp,undoAnd AB Ap Bp (Ne.symm tA) (Ne.symm tB) (Ne.symm tp) s⟩
  | [a] =>
    simp at hp hq
    have ap := Ne.symm hp
    have aq := Ne.symm hq
    have hc : Avoid e [.toffoli A B q] := by simp [Avoid,dest,qe]
    refine ⟨_,_,cat hc (noOR (a := a) (b := q) pe),cat (noOR (a := a) (b := q) pe) hc,
      le_rfl,le_rfl,fun s => ⟨_,chain (gated AB Aq Bq s) (runOR aq ap (Ne.symm pq) _),?_,?_⟩⟩
    · intro sp sq
      rw [xorAt,xorAway _ _ pq,xorAway _ _ aq,xorAt]
      simp [sp,sq]
    · intro t ht tp tq tA tB
      have at' : a ≠ t := by simp at ht; exact Ne.symm ht
      refine ⟨(xorAway _ _ tp).trans (xorAway _ _ tq),fun r => ?_⟩
      exact chain (undoOR aq ap (Ne.symm pq) at' (Ne.symm tq) (Ne.symm tp) _ r)
        (undoAnd AB Aq Bq (Ne.symm tA) (Ne.symm tB) (Ne.symm tq) s r)
  | a::b::ys =>
    let zs := ys

    have hh : a ≠ b ∧ a ∉ zs ∧ b ∉ zs ∧ zs.Nodup := by
      simp only [List.nodup_cons,List.mem_cons,not_or] at hn
      unfold zs
      tauto
    have ev (i : Fin w) (hi : i ∉ a::b::ys) : i ≠ a ∧ i ≠ b ∧ i ∉ zs := by
      simp only [List.mem_cons,not_or] at hi
      exact ⟨hi.1,hi.2.1,by simpa [zs] using hi.2.2⟩
    obtain ⟨pa,pb,pz⟩ := ev p hp
    obtain ⟨qa,qb,qz⟩ := ev q hq
    obtain ⟨ea,eb,ez⟩ := ev e he
    obtain ⟨ab,az,bz,nz⟩ := hh
    obtain ⟨Aa,Ab,Az⟩ := ev A Ax
    obtain ⟨Ba,Bb,Bz⟩ := ev B Bx
    obtain ⟨C,D,hc,hd,tc,td,run⟩ := makeTail A B zs a b e
      ⟨nz,az,bz,ez,ab,Ne.symm ea,Ne.symm eb⟩ ⟨Az,Bz,AB,Aa,Ab,Ba,Bb⟩
    refine ⟨(gateOR a b q ++ C) ++ gateOR q a p, (gateOR q a p ++ D) ++ gateOR a b q,
      cat (cat (noOR qe) hc) (noOR pe),cat (cat (noOR pe) hd) (noOR qe),?_,?_,?_⟩
    · have cost (i j k : Fin w) : toffoliCount (gateOR i j k) = 1 := rfl
      simp [cost]; unfold zs at tc; omega
    · have cost (i j k : Fin w) : toffoliCount (gateOR i j k) = 1 := rfl
      simp [cost]; unfold zs at td; omega
    intro s
    let v := xorWire s q (s a || s b)
    obtain ⟨u,hu,hit,off⟩ := run v
    have uq := (off q qz qa qb (Ne.symm Aq) (Ne.symm Bq)).1
    have up := (off p pz pa pb (Ne.symm Ap) (Ne.symm Bp)).1
    refine ⟨_,chain (chain (runOR ab (Ne.symm qa) (Ne.symm qb) s) hu)
      (runOR qa (Ne.symm pq) (Ne.symm pa) u),?_,?_⟩
    · intro sp sq
      have hx : zs.any v = zs.any s := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        apply exists_congr
        intro i
        by_cases hi : i ∈ zs
        · rw [show v i = s i from xorAway s _ (fun h => qz (h ▸ hi))]
        · simp [hi]
      have hq' : u q = (s a || s b) := by rw [uq]; simp [v,sq]
      have hp' : u p = false := by rw [up]; exact (xorAway _ _ pq).trans sp
      rw [xorAt,hq',hp']
      by_cases h : (s a || s b) = true
      · simp only [List.any_cons,← Bool.or_assoc,h]; simp
      have ha : s a = false := by cases ha : s a; rfl; simp [ha] at h
      have hb : s b = false := by cases hb : s b; rfl; simp [hb] at h
      rw [hit ((xorAway s _ (Ne.symm qa)).trans ha) ((xorAway s _ (Ne.symm qb)).trans hb),hx]
      rw [show v A = s A from xorAway _ _ Aq, show v B = s B from xorAway _ _ Bq]
      simp [ha,hb,zs]
    · intro t ht tp tq tA tB
      obtain ⟨ta,tb,tz⟩ := ev t ht
      obtain ⟨ut,back⟩ := off t tz ta tb tA tB
      refine ⟨(xorAway _ _ tp).trans (ut.trans (xorAway _ _ tq)),fun r => ?_⟩
      exact chain (chain (undoOR qa (Ne.symm pq) (Ne.symm pa) (Ne.symm tq)
        (Ne.symm ta) (Ne.symm tp) u r) (back r))
        (undoOR ab (Ne.symm qa) (Ne.symm qb) (Ne.symm ta) (Ne.symm tb) (Ne.symm tq) s r)
termination_by xs.length
decreasing_by simp [heq]

private def dirty (e a b d t : Fin w) : Circ w :=
  ((gateOR a b d ++ [.toffoli e d t]) ++ gateOR a b d) ++ [.toffoli e d t]
private lemma noAnd {a b t e : Fin w} (te : t ≠ e) : Avoid e [.toffoli a b t] := by
  simp [Avoid,dest,te]
private lemma noDirty {e a b d t : Fin w} (de : d ≠ e) (te : t ≠ e) :
    Avoid e (dirty e a b d t) := cat (cat (cat (noOR de) (noAnd te)) (noOR de)) (noAnd te)

private lemma makeGap (gs : List (Fin w)) (A B e t z : Fin w)
    (h : Ready gs z t e) (extra : Extra gs z t A B) (Ae : A ≠ e) (Be : B ≠ e) :
    ∃ C : Circ w, Avoid e C ∧ toffoliCount C ≤ 2*gs.length+4 ∧
    ∀ s : W w, s z = false → evalCircuit C s =
      some (xorWire s t (s e && (gs.any s || (s A && s B)))) := by
  obtain ⟨hn,hz,ht,he,zt,ze,te⟩ := h
  obtain ⟨Ag,Bg,AB,Az,At,Bz,Bt⟩ := extra
  match gs with
  | [] =>
    refine ⟨([.toffoli A B z] ++ [.toffoli e z t]) ++ [.toffoli A B z],
      cat (cat (noAnd ze) (noAnd te)) (noAnd ze),by change 3 ≤ 4; decide,?_⟩
    intro s sz
    have M := gated (Ne.symm ze) (Ne.symm te) zt (xorWire s z (s A && s B))
    rw [xorAt,xorAway _ _ (Ne.symm ze),sz,Bool.false_xor] at M
    simp only [List.any_nil,Bool.false_or]
    exact chain (chain (gated AB Az Bz s) M) (undoAnd AB Az Bz At Bt zt s _)
  | [a] =>
    simp at hz ht he Ag Bg
    refine ⟨([.toffoli A B z] ++ dirty e a z A t) ++ [.toffoli A B z],
      cat (cat (noAnd ze) (noDirty Ae te)) (noAnd ze),le_rfl,?_⟩
    intro s sz
    have M := orDirty (Ne.symm hz) (Ne.symm Ag) (Ne.symm Az) (Ne.symm Ae)
      (Ne.symm te) At (Ne.symm ht) zt (xorWire s z (s A && s B))
    rw [xorAt,xorAway _ _ (Ne.symm ze),xorAway _ _ (Ne.symm hz),sz,Bool.false_xor] at M
    simp only [List.any_cons,List.any_nil,Bool.or_false]
    exact chain (chain (gated AB Az Bz s) M) (undoAnd AB Az Bz At Bt zt s _)
  | a::b::ys =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn hz ht he Ag Bg
    obtain ⟨⟨ab,ay⟩,by',ny⟩ := hn
    obtain ⟨za,zb,zy⟩ := hz
    obtain ⟨ta,tb,ty⟩ := ht
    obtain ⟨ea,eb,ey⟩ := he
    obtain ⟨Aa,Ab,Ay⟩ := Ag
    obtain ⟨Ba,Bb,By⟩ := Bg
    obtain ⟨C,D,hc,hd,tc,td,run⟩ := makeTail A B ys a b e
      ⟨ny,ay,by',ey,ab,Ne.symm ea,Ne.symm eb⟩ ⟨Ay,By,AB,Aa,Ab,Ba,Bb⟩
    refine ⟨(((gateOR a b z ++ C) ++ dirty e z a A t) ++ D) ++ gateOR a b z,
      cat (cat (cat (cat (noOR ze) hc) (noDirty Ae te)) hd) (noOR ze),?_,?_⟩
    · simp only [countApp,show toffoliCount (gateOR a b z) = 1 by rfl,
        show toffoliCount (dirty e z a A t) = 4 by rfl,List.length_cons]; omega
    intro s sz
    let v := xorWire s z (s a || s b)
    obtain ⟨u,hu,hit,off⟩ := run v
    have uz : u z = (s a || s b) := by
      rw [(off z zy za zb (Ne.symm Az) (Ne.symm Bz)).1]; simp [v,sz]
    have ue : u e = s e := (off e ey ea eb (Ne.symm Ae) (Ne.symm Be)).1.trans
      (xorAway _ _ (Ne.symm ze))
    have eq : (u z || u a) = ((a::b::ys).any s || (s A && s B)) := by
      rw [uz]
      by_cases h : (s a || s b) = true
      · simp only [List.any_cons,← Bool.or_assoc,h]; simp
      have ha : s a = false := by cases ha : s a; rfl; simp [ha] at h
      have hb : s b = false := by cases hb : s b; rfl; simp [hb] at h
      have hv : v = s := by simp [v,ha,hb,xorWire]
      rw [hit ((xorAway s _ (Ne.symm za)).trans ha) ((xorAway s _ (Ne.symm zb)).trans hb),hv]
      simp [ha,hb]
    have M := orDirty za (Ne.symm Az) (Ne.symm Aa) (Ne.symm Ae) (Ne.symm te)
      At zt (Ne.symm ta) u
    rw [ue,eq] at M
    exact chain (chain (chain (chain (runOR ab (Ne.symm za) (Ne.symm zb) s) hu) M)
      ((off t ty ta tb (Ne.symm At) (Ne.symm Bt)).2 _))
      (undoOR ab (Ne.symm za) (Ne.symm zb) (Ne.symm ta) (Ne.symm tb) zt s _)

private lemma assemble (xs gs : List (Fin w)) (A t p q z e : Fin w)
    (ready : Ready xs p q e) (gap : Ready gs z t e) (ext : Extra gs z t A p)
    (Ae : A ≠ e) (Ax : A ∉ xs) (tx : t ∉ xs) (zx : z ∉ xs)
    (Aq : A ≠ q) (tq : t ≠ q) (zq : z ≠ q)
    (dis : ∀ i ∈ gs, i ∉ xs ∧ i ≠ q) :
    ∃ C : Circ w, Avoid e C ∧ toffoliCount C ≤ 2*(xs.length-1)+2*gs.length+5 ∧
      ∀ s : W w, s p = false → s q = false → s z = false →
      evalCircuit C s = some (xorWire (xorWire s t (s e && (gs.any s || (s A && xs.any s))))
        A (s e && xs.any s)) := by
  obtain ⟨C,D,hc,hd,tc,td,run⟩ := makeOR xs p q e ready
  obtain ⟨_,_,_,ex,_,pe,qe⟩ := ready
  obtain ⟨M,hm,tm,mid⟩ := makeGap gs A p e t z gap ext Ae pe
  obtain ⟨_,_,_,_,_,_,te⟩ := gap
  obtain ⟨_,pg,Ap,_,At,pz,pt⟩ := ext
  refine ⟨((C ++ M) ++ [.toffoli e p A]) ++ D,cat (cat (cat hc hm) (noAnd Ae)) hd,?_,?_⟩
  · simp only [countApp,show toffoliCount [.toffoli e p A] = 1 by rfl]; omega
  intro s sp sq sz
  obtain ⟨u,hu,hit,off⟩ := run s
  have ue := (off e ex (Ne.symm pe) (Ne.symm qe)).1
  have up := hit sp sq
  have ua := (off A Ax Ap Aq).1
  have uz := (off z zx (Ne.symm pz) zq).1.trans sz
  have ug : gs.any u = gs.any s := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    apply exists_congr
    intro i
    by_cases h : i ∈ gs
    · have hh := dis i h
      rw [(off i hh.1 (fun eq => pg (eq ▸ h)) hh.2).1]
    · simp [h]
  have hM := mid u uz
  rw [ue,ug,ua,up] at hM
  let b := s e && (gs.any s || (s A && xs.any s))
  have hA := gated (Ne.symm pe) (Ne.symm Ae) (Ne.symm Ap) (xorWire u t b)
  rw [xorAway _ _ (Ne.symm te),xorAway _ _ pt,ue,up] at hA
  obtain ⟨v,_,_,off'⟩ := run (xorWire s t b)
  have hv := (off' A Ax Ap Aq).2 false
  have id0 (y : W w) : xorWire y A false = y := by simp [xorWire]
  rw [id0,id0] at hv
  have eq := uniqueInput D hv ((off t tx (Ne.symm pt) tq).2 b)
  have hD := (off' A Ax Ap Aq).2 (s e && xs.any s)
  rw [eq] at hD
  exact chain (chain (chain hu hM) hA) hD

private lemma xorData (v : W d) (δ : W 0) (k : Fin d) (b : Bool) :
    xorWire (start 3 v δ) (dat 3 k) b = start 3 (xorWire v k b) δ := by
  apply finishState
  · intro i
    by_cases hi : i = k
    · subst i; simp
    · rw [xorAway _ _ ((datInj 3).ne hi),xorAway _ _ hi,getData]
  · intro i
    rw [xorAway _ _ (Ne.symm (different _ _)),getAnc]
theorem solution (n : ℕ) (i j : Fin n) (hij : i < j) :
    ∃ C : List (RGate (n+2+3+0)),
      (∀ g ∈ C, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
      Computes (d := n+2) (a := 3) (e := 0) C (fun _ => True)
        (fun v =>
          let r := decide (∃ k : Fin (n+2), (1 ≤ k.val ∧ k.val ≤ i.val+1) ∧ v k = true)
          let g := decide (∃ k : Fin (n+2), (i.val+2 < k.val ∧ k.val < j.val+2) ∧ v k = true)
          xorWire (xorWire v j.succ.succ (v 0 && (g || (v i.succ.succ && r))))
            i.succ.succ (v 0 && r)) ∧
      toffoliCount C ≤ 2*j.val + 3 := by
  let e := dat 3 (0 : Fin (n+2))
  let A := dat 3 i.succ.succ
  let t := dat 3 j.succ.succ
  let p := anc (n+2) (0 : Fin 3)
  let q := anc (n+2) (1 : Fin 3)
  let z := anc (n+2) (2 : Fin 3)
  let ix := fun k : Fin (i.val+1) => (⟨k.val+1,by omega⟩ : Fin (n+2))
  let iy := fun k : Fin (j.val-i.val-1) => (⟨i.val+3+k.val,by omega⟩ : Fin (n+2))
  let xs := List.ofFn (fun k => dat 3 (ix k))
  let gs := List.ofFn (fun k => dat 3 (iy k))
  have eqX (l : Fin (n+2+3+0)) : l ∈ xs ↔ 1 ≤ l.val ∧ l.val ≤ i.val+1 := by
    simp only [xs,List.mem_ofFn]
    constructor
    · rintro ⟨k,rfl⟩
      simp [dat,ix]; omega
    · intro h
      refine ⟨⟨l.val-1,by omega⟩,?_⟩
      apply Fin.ext; simp [dat,ix]; omega
  have eqG (l : Fin (n+2+3+0)) : l ∈ gs ↔ i.val+2 < l.val ∧ l.val < j.val+2 := by
    simp only [gs,List.mem_ofFn]
    constructor
    · rintro ⟨k,rfl⟩
      simp [dat,iy]; omega
    · intro h
      refine ⟨⟨l.val-(i.val+3),by omega⟩,?_⟩
      apply Fin.ext; simp [dat,iy]; omega
  have nx : xs.Nodup := by
    apply List.nodup_ofFn.mpr
    intro u v h
    have H := congrArg Fin.val (datInj 3 h)
    simp [ix] at H
    exact Fin.ext H
  have ng : gs.Nodup := by
    apply List.nodup_ofFn.mpr
    intro u v h
    have H := congrArg Fin.val (datInj 3 h)
    simp [iy] at H
    exact Fin.ext H
  have ev : e.val = 0 := rfl
  have av : A.val = i.val+2 := rfl
  have tv : t.val = j.val+2 := rfl
  have pv : p.val = n+2 := rfl
  have qv : q.val = n+3 := rfl
  have zv : z.val = n+4 := rfl
  have hx : Ready xs p q e := by
    refine ⟨nx,?_,?_,?_,?_,?_,?_⟩ <;> (try simp only [eqX]) <;> omega
  have hg : Ready gs z t e := by
    refine ⟨ng,?_,?_,?_,?_,?_,?_⟩ <;> (try simp only [eqG]) <;> omega
  have he : Extra gs z t A p := by
    unfold Extra; rw [eqG,eqG]; omega
  obtain ⟨C,hc,tc,run⟩ := assemble xs gs A t p q z e hx hg he (by omega)
    (by rw [eqX]; omega) (by rw [eqX]; omega) (by rw [eqX]; omega)
    (by omega) (by omega) (by omega) (by intro k hk; rw [eqG] at hk; rw [eqX]; omega)
  refine ⟨C,?_,?_,?_⟩
  · intro g hm
    specialize hc g hm
    cases g <;> exact hc
  · intro v _ δ
    let s := start 3 v δ
    have H := run s (getAnc v δ _) (getAnc v δ _) (getAnc v δ _)
    have conv (ls : List (Fin (n+2+3+0))) (P : ℕ → Prop) [DecidablePred P]
        (h : ∀ k, k ∈ ls ↔ P k.val) (lt : ∀ k, P k → k < n+2) :
        ls.any s = decide (∃ k : Fin (n+2), P k.val ∧ v k = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,decide_eq_true_eq,h]
      constructor
      · rintro ⟨k,hk,hs⟩
        let u : Fin (n+2) := ⟨k.val,lt _ hk⟩
        have eq : k = dat 3 u := Fin.ext rfl
        exact ⟨u,hk,(getData 3 v δ u).symm.trans ((congrArg s eq.symm).trans hs)⟩
      · rintro ⟨k,hk,hv⟩
        exact ⟨dat 3 k,hk,(getData 3 v δ k).trans hv⟩
    have X := conv xs (fun k => 1 ≤ k ∧ k ≤ i.val+1) eqX (by intro k h; omega)
    have G := conv gs (fun k => i.val+2 < k ∧ k < j.val+2) eqG (by intro k h; omega)
    rw [X,G] at H
    unfold s A e t at H
    rw [getData,getData,xorData,xorData] at H
    exact H
  · simp [xs,gs] at tc; omega
