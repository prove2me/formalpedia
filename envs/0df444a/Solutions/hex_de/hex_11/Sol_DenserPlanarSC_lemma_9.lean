-- Prove2me | solution 1 for DenserPlanarSC.lemma_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:26:27.431486+00:00
-- url     : https://prove2.me/submissions/b8e13920-0a1d-421b-9784-c15d9069e45e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs
import Theorems.hex_46.hex_23.Thm_DenserPlanarSC_compare_logstar
import Theorems.hex_84.hex_d8.Thm_DenserPlanarSC_compare_from_controlled_adders
import Theorems.hex_bb.hex_95.Thm_DenserPlanarSC_odd_add_three_clean
import Theorems.hex_07.hex_3d.Thm_DenserPlanarSC_odd_add_one_dirty

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000
private abbrev W (n : ℕ) := Fin n → Bool
variable {w n : ℕ}

private abbrev Mode (w : ℕ) := Option (Fin w)
private abbrev Circ (w : ℕ) := List (RGate w)
private def ena (m : Mode w) (s : W w) : Bool :=
  match m with
  | none => true
  | some c => s c
private def free (m : Mode w) (i : Fin w) := m ≠ some i
private def pulse (m : Mode w) (k : Bool) (x : Fin w) : Circ w :=
  if k then match m with
  | none => [.not x]
  | some c => [.cnot c x]
  else []

@[simp] private lemma countApp (C D : Circ w) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  simp [toffoliCount]
@[simp] private lemma pulseCost (m : Mode w) (k : Bool) (x : Fin w) :
    toffoliCount (pulse m k x) = 0 := by cases k <;> cases m <;> rfl

private lemma chain {C D : Circ w} {s t u : W w} (h : evalCircuit C s = some t)
    (g : evalCircuit D t = some u) : evalCircuit (C ++ D) s = some u := by
  unfold evalCircuit at *
  rw [List.foldl_append,h,g]

@[simp] private lemma xorAt (s : W w) (i : Fin w) (b : Bool) :
    xorWire s i b i = (s i ^^ b) := by simp [xorWire]
private lemma xorAway (s : W w) {i j : Fin w} (b : Bool) (h : j ≠ i) :
    xorWire s i b j = s j := Function.update_of_ne h _ _
private lemma enaXor {m : Mode w} {i : Fin w} (h : free m i) (s : W w) (b : Bool) :
    ena m (xorWire s i b) = ena m s := by
  cases m with
  | none => rfl
  | some c =>
    exact xorAway s b (show c ≠ i by simpa [free] using h)

private lemma pulseRun (m : Mode w) (k : Bool) (x : Fin w)
    (h : k = true → free m x) (s : W w) :
    evalCircuit (pulse m k x) s = some (xorWire s x (k && ena m s)) := by
  cases k with
  | false => simp [pulse,evalCircuit,xorWire]
  | true =>
    cases m with
    | none => rfl
    | some c =>
      have hn : c ≠ x := by simpa [free] using h
      simp [pulse,evalCircuit,RGate.apply,ena,hn]

private def sumGate (m : Mode w) (k : Bool) (x r : Fin w) : Circ w :=
  [.cnot r x] ++ pulse m k x
@[simp] private lemma sumCost (m : Mode w) (k : Bool) (x r : Fin w) :
    toffoliCount (sumGate m k x r) = 0 := by
  rw [sumGate,countApp,pulseCost]; rfl
private lemma sumRun (m : Mode w) (k : Bool) (x r : Fin w)
    (hx : free m x) (hr : x ≠ r) (s : W w) :
    evalCircuit (sumGate m k x r) s =
      some (xorWire s x (s r ^^ (k && ena m s))) := by
  have h : evalCircuit [.cnot r x] s = some (xorWire s x (s r)) := by
    simp [evalCircuit,RGate.apply,Ne.symm hr]
  have H := chain h (pulseRun m k x (fun _ => hx) _)
  rw [enaXor hx] at H
  simpa [sumGate,xorWire,Bool.xor_assoc] using H

private def maj (a b c : Bool) := ((a ^^ c) && (b ^^ c)) ^^ c

private structure Safe (m : Mode w) (k : Bool) (x r t : Fin w) : Prop where
  xr : x ≠ r
  xt : x ≠ t
  rt : r ≠ t
  fx : free m x
  fr : k = true → free m r
  ft : free m t

private def mask (m : Mode w) (k : Bool) (x r : Fin w) :=
  pulse m k x ++ pulse m k r
private def masked (s : W w) (x r : Fin w) (b : Bool) :=
  xorWire (xorWire s x b) r b

private lemma maskRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) :
    evalCircuit (mask m k x r) s = some (masked s x r (k && ena m s)) := by
  have H := chain (pulseRun m k x (fun _ => h.fx) s) (pulseRun m k r h.fr _)
  rw [enaXor h.fx] at H
  exact H

private lemma maskedEna {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) (b : Bool) :
    (k && ena m (masked s x r b)) = (k && ena m s) := by
  by_cases hk : k = true
  · rw [masked,enaXor (h.fr hk),enaXor h.fx]
  · simp [hk]

private lemma undoMask {x r t : Fin w} (hxr : x ≠ r) (hxt : x ≠ t) (hrt : r ≠ t)
    (s : W w) (b z : Bool) :
    masked (xorWire (masked s x r b) t z) x r b = xorWire s t z := by
  funext i
  by_cases hi : i = x
  · subst i; simp [masked,xorAway _ _ hxr,xorAway _ _ hxt]
  by_cases hj : i = r
  · subst i; simp [masked,xorAway _ _ (Ne.symm hxr),xorAway _ _ hrt]
  by_cases ht : i = t
  · subst i; simp [masked,xorAway _ _ hi,xorAway _ _ hj]
  simp [masked,xorAway _ _ hi,xorAway _ _ hj,xorAway _ _ ht]

private def core (undo : Bool) (m : Mode w) (k : Bool) (x r t : Fin w) : Circ w :=
  mask m k x r ++ [if undo then .andUncompute x r t else .toffoli x r t] ++ mask m k x r

private def prodBit (a b c : Bool) := (a ^^ c) && (b ^^ c)
private lemma coreRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (undo : Bool) (s : W w)
    (hu : undo = true → s t = prodBit (s x) (s r) (k && ena m s)) :
    evalCircuit (core undo m k x r t) s =
      some (xorWire s t (prodBit (s x) (s r) (k && ena m s))) := by
  let b := k && ena m s
  let z := prodBit (s x) (s r) b
  let u := masked s x r b
  have hp : (u x && u r) = z := by
    simp [u,masked,z,prodBit,xorAway _ _ h.xr,xorAway _ _ (Ne.symm h.xr)]
  have ht : u t = s t := by
    simp [u,masked,xorAway _ _ (Ne.symm h.xt),xorAway _ _ (Ne.symm h.rt)]
  have mid : evalCircuit [if undo then RGate.andUncompute x r t else .toffoli x r t] u =
      some (xorWire u t z) := by
    cases undo with
    | false => simp [evalCircuit,RGate.apply,h.xr,h.xt,h.rt,hp]
    | true =>
      have hz : u t = z := ht.trans (hu rfl)
      simp [evalCircuit,RGate.apply,h.xr,h.xt,h.rt,hp,hz,xorWire]
  have back := maskRun h (xorWire u t z)
  rw [enaXor h.ft,show (k && ena m u) = b from maskedEna h s b] at back
  have H := chain (chain (maskRun h s) mid) back
  rw [show masked (xorWire u t z) x r b = xorWire s t z from undoMask h.xr h.xt h.rt s b z] at H
  exact H

private def forward (m : Mode w) (k : Bool) (x r t : Fin w) :=
  core false m k x r t ++ pulse m k t
private def eraseCarry (m : Mode w) (k : Bool) (x r t : Fin w) :=
  pulse m k t ++ core true m k x r t

@[simp] private lemma maskCost (m : Mode w) (k : Bool) (x r : Fin w) :
    toffoliCount (mask m k x r) = 0 := by simp [mask]
@[simp] private lemma forwardCost (m : Mode w) (k : Bool) (x r t : Fin w) :
    toffoliCount (forward m k x r t) = 1 := by
  rw [forward,countApp,core,countApp,countApp,maskCost,pulseCost]; rfl
@[simp] private lemma eraseCost (m : Mode w) (k : Bool) (x r t : Fin w) :
    toffoliCount (eraseCarry m k x r t) = 0 := by
  rw [eraseCarry,countApp,core,countApp,countApp,maskCost,pulseCost]; rfl
private lemma forwardRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) :
    evalCircuit (forward m k x r t) s = some (xorWire s t (maj (s x) (s r) (k && ena m s))) := by
  have H := chain (coreRun h false s (by simp)) (pulseRun m k t (fun _ => h.ft) _)
  rw [enaXor h.ft] at H
  simpa [forward,xorWire,Bool.xor_assoc,maj,prodBit] using H

private lemma eraseRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) (ht : s t = maj (s x) (s r) (k && ena m s)) :
    evalCircuit (eraseCarry m k x r t) s = some (Function.update s t false) := by
  let u := xorWire s t (k && ena m s)
  have hu : u t = prodBit (u x) (u r) (k && ena m u) := by
    unfold u
    rw [xorAt,xorAway _ _ h.xt,xorAway _ _ h.rt,enaXor h.ft,ht]
    simp [maj,prodBit]
  have H := coreRun h true u (fun _ => hu)
  rw [← hu] at H
  have eq : xorWire u t (u t) = Function.update s t false := by simp [xorWire,u]
  rw [eq] at H
  exact chain (pulseRun m k t (fun _ => h.ft) s) H
private lemma splitNat (y : ℕ) : ∃ k z, y = Nat.bit k z := by
  rcases Nat.even_or_odd y with ⟨z,h⟩|⟨z,h⟩
  · exact ⟨false,z,by simp; omega⟩
  · exact ⟨true,z,by simp; omega⟩
private lemma valStep (v : W (n+1)) :
    bitsToNat v = Nat.bit (v 0) (bitsToNat (fun i : Fin n => v i.succ)) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_succ,pow_succ,Fin.val_zero,pow_zero]
  have aux (i : Fin n) : (if v i.succ then 2^i.val * 2 else 0) =
      (if v i.succ then 2^i.val else 0) * 2 := by split <;> simp
  simp_rw [aux,← Finset.sum_mul]
  cases v 0 <;> simp <;> ring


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


private def borrow (y : ℕ) (r : Bool) (X : ℕ) := decide (X < y + (!r).toNat)
private lemma transition (k a r : Bool) (z X : ℕ) :
    borrow (Nat.bit k z) r (Nat.bit a X) = borrow z (maj a r (!k)) X := by
  cases k <;> cases a <;> cases r <;> simp [borrow,maj] <;> omega

private lemma restore {r t : Fin w} (hrt : r ≠ t) (s : W w) (hs : s r = false) (b q : Bool) :
    Function.update (xorWire (xorWire s r b) t q) r false = xorWire s t q := by
  funext j
  by_cases hj : j = r
  · subst j; simp [xorAway _ _ hrt,hs]
  · simp [xorWire, Function.update_apply,hj,Ne.symm hrt]

private lemma buildCmp (n : ℕ) (y : ℕ) (hy : y < 2^(n+1))
    (x : Fin (n+1) → Fin w) (r t : Fin w) (p : Fin n → Fin w)
    (hx : Function.Injective x) (hp : Function.Injective p)
    (xr : ∀ i, x i ≠ r) (xt : ∀ i, x i ≠ t) (rt : r ≠ t)
    (xp : ∀ i j, x i ≠ p j) (rp : ∀ j, r ≠ p j) (tp : ∀ j, t ≠ p j) :
    ∃ C : Circ w, toffoliCount C ≤ n+1 ∧ ∀ s : W w, (∀ j, s (p j) = false) →
      evalCircuit C s = some (xorWire s t (borrow y (s r) (bitsToNat (s ∘ x)))) := by
  induction n generalizing y r with
  | zero =>
    obtain ⟨k,z,rfl⟩ := splitNat y
    have hz : z = 0 := by cases k <;> simp at hy <;> omega
    subst z
    refine ⟨forward none (!k) (x 0) r t ++ pulse none true t,by simp,?_⟩
    intro s _
    have h : Safe none (!k) (x 0) r t := ⟨xr _,xt _,rt,by simp [free],by simp [free],by simp [free]⟩
    have H := chain (forwardRun h s) (pulseRun none true t (by simp [free]) _)
    rw [H,valStep]
    simp [ena,xorWire,bitsToNat,borrow,maj]
    cases k <;> cases s (x 0) <;> cases s r <;> simp
  | succ n ih =>
    obtain ⟨k,z,rfl⟩ := splitNat y
    have hz : z < 2^(n+1) := by rw [pow_succ] at hy; cases k <;> simp at hy <;> omega
    obtain ⟨C,hc,run⟩ := ih z hz (x ∘ Fin.succ) (p 0) (p ∘ Fin.succ)
      (hx.comp (Fin.succ_injective _)) (hp.comp (Fin.succ_injective _))
      (fun i => xp _ _) (fun i => xt _) (Ne.symm (tp _)) (fun i j => xp _ _)
      (fun j he => Fin.succ_ne_zero j (hp he.symm)) (fun j => tp _)
    refine ⟨(forward none (!k) (x 0) r (p 0) ++ C) ++ eraseCarry none (!k) (x 0) r (p 0),
      by simp; omega,?_⟩
    intro s hs
    have h : Safe none (!k) (x 0) r (p 0) :=
      ⟨xr _,xp _ _,rp _,by simp [free],by simp [free],by simp [free]⟩
    let b := maj (s (x 0)) (s r) (!k)
    let u := xorWire s (p 0) b
    have hu : u (p 0) = b := by simp [u,hs]
    have HK := run u (fun j => (xorAway s b (fun he => Fin.succ_ne_zero j (hp he))).trans (hs _))
    have eq : u ∘ (x ∘ Fin.succ) = fun i : Fin (n+1) => s (x i.succ) :=
      funext fun i => xorAway s b (xp _ _)
    rw [eq,hu] at HK
    let q := borrow z b (bitsToNat (fun i : Fin (n+1) => s (x i.succ)))
    have he := eraseRun h (xorWire u t q) (by
      rw [xorAway _ _ (Ne.symm (tp _)),hu,xorAway _ _ (xt _),xorAway _ _ rt]
      simp [u,xorAway _ _ (xp 0 0),xorAway _ _ (rp 0),ena,b])
    have hf := forwardRun h s
    simp only [ena,Bool.and_true] at hf
    have H := chain (chain hf HK) he
    rw [restore (Ne.symm (tp 0)) s (hs 0) b q] at H
    rw [valStep,transition]
    exact H
variable {w u d a e a' e' : ℕ}

private def reroute (J : Fin w → Fin u) : RGate w → RGate u
  | .not t => .not (J t)
  | .cnot i t => .cnot (J i) (J t)
  | .toffoli i j t => .toffoli (J i) (J j) (J t)
  | .andUncompute i j t => .andUncompute (J i) (J j) (J t)

private lemma countMap (J : Fin w → Fin u) (C : List (RGate w)) :
    toffoliCount (C.map (reroute J)) = toffoliCount C := by
  unfold toffoliCount
  induction C with
  | nil => rfl
  | cons g C ih => cases g <;> simp [reroute,ih]

open Classical in
private def overlay (J : Fin w → Fin u) (s : W u) (x : W w) : W u :=
  fun k => if h : ∃ i, J i = k then x h.choose else s k

private lemma readAt (J : Fin w → Fin u) (hj : Function.Injective J)
    (s : W u) (x : W w) (i : Fin w) : overlay J s x (J i) = x i := by
  have h : ∃ j, J j = J i := ⟨i,rfl⟩
  unfold overlay
  rw [dif_pos h,hj h.choose_spec]

private lemma packUpdate (J : Fin w → Fin u) (hj : Function.Injective J)
    (s : W u) (x : W w) (i : Fin w) (b : Bool) :
    overlay J s (Function.update x i b) = Function.update (overlay J s x) (J i) b := by
  funext k
  by_cases h : J i = k
  · subst k; simp [readAt J hj]
  rw [Function.update_of_ne (Ne.symm h)]
  unfold overlay
  split
  next hk =>
    exact Function.update_of_ne (show hk.choose ≠ i by
      intro he; exact h (he ▸ hk.choose_spec)) _ _
  · rfl

private lemma routeGate (J : Fin w → Fin u) (hj : Function.Injective J)
    (s : W u) (g : RGate w) (x : W w) :
    (reroute J g).apply (overlay J s x) = (g.apply x).map (overlay J s) := by
  cases g <;> simp only [reroute,RGate.apply,xorWire,readAt J hj, ne_eq,hj.eq_iff] <;>
    (try split_ifs) <;> simp [packUpdate J hj]

private lemma routeRun (J : Fin w → Fin u) (hj : Function.Injective J)
    (s : W u) (C : List (RGate w)) (x y : W w) (h : evalCircuit C x = some y) :
    evalCircuit (C.map (reroute J)) (overlay J s x) = some (overlay J s y) := by
  have aux (L : List (RGate w)) (p : Option (W w)) :
      (L.map (reroute J)).foldl (fun r g => r.bind g.apply) (p.map (overlay J s)) =
      (L.foldl (fun r g => r.bind g.apply) p).map (overlay J s) := by
    induction L generalizing p with
    | nil => rfl
    | cons g L ih =>
      simp only [List.map_cons,List.foldl_cons]
      cases p with
      | none => exact ih none
      | some z =>
        simp only [Option.map_some,Option.bind_some,routeGate J hj]
        exact ih _
  exact (aux C (some x)).trans (congrArg (Option.map (overlay J s)) h)

private lemma overlayEq (J : Fin w → Fin u) (s t : W u) (x : W w)
    (h : ∀ i, t (J i) = x i) (ho : ∀ k, (¬∃ i, J i = k) → s k = t k) :
    overlay J s x = t := by
  funext k
  unfold overlay
  split
  next hi => rw [← h,hi.choose_spec]
  next hi => exact ho k hi

private def shiftWires (d : ℕ) (ha : a ≤ a') (he : e ≤ e') :
    Fin (d+a+e) → Fin (d+1+a'+e') :=
  Fin.append (Fin.append
    (fun i : Fin d => (i.succ.castAdd a').castAdd e')
    (fun i : Fin a => (Fin.natAdd (d+1) (i.castLE ha)).castAdd e'))
    (fun i : Fin e => Fin.natAdd (d+1+a') (i.castLE he))

private lemma shiftInj (d : ℕ) (ha : a ≤ a') (he : e ≤ e') :
    Function.Injective (shiftWires d ha he) := by
  unfold shiftWires
  rw [Fin.append_injective_iff,Fin.append_injective_iff]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i j h; apply Fin.ext; simpa using congrArg Fin.val h
  · intro i j h; apply Fin.ext; simpa using congrArg Fin.val h
  · intro i j h
    have := congrArg Fin.val h
    simp at this
    omega
  · intro i j h; apply Fin.ext; simpa using congrArg Fin.val h
  · intro i j
    cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;>
      intro h <;> have H := congrArg Fin.val h <;> simp at H <;> omega

private def prepend (b : Bool) (x : W d) : W (d+1) := Fin.cons b x

private lemma layoutShift (ha : a ≤ a') (he : e ≤ e') (x : W d) (b : Bool) (δ : W e')
    (i : Fin (d+a+e)) :
    layout (prepend b x) (fun _ : Fin a' => false) δ (shiftWires d ha he i) =
    layout x (fun _ : Fin a => false) (fun j : Fin e => δ (j.castLE he)) i := by
  unfold layout shiftWires prepend
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · cases l using Fin.addCases <;> simp
  · simp

private lemma outside (ha : a ≤ a') (he : e ≤ e') (x y : W d) (b : Bool) (δ : W e')
    (i : Fin (d+1+a'+e')) (hi : ¬∃ j, shiftWires d ha he j = i) :
    layout (prepend b x) (fun _ : Fin a' => false) δ i =
    layout (prepend b y) (fun _ : Fin a' => false) δ i := by
  unfold layout prepend
  cases i using Fin.addCases with
  | right => simp
  | left l =>
    cases l using Fin.addCases with
    | right => simp
    | left k =>
      cases k using Fin.cases with
      | zero => simp
      | succ j =>
        exact (hi ⟨(j.castAdd a).castAdd e, by simp [shiftWires]⟩).elim

private abbrev Fits (d a e : ℕ) (f : W d → W d) (B : ℝ) :=
  Realizable d a e (fun _ => True) f (fun t => (t:ℝ) ≤ B)

private lemma liftLow (ha : a ≤ a') (he : e ≤ e') {f : W d → W d}
    {g : W (d+1) → W (d+1)} (hg : ∀ b x, g (prepend b x) = prepend b (f x))
    {B B' : ℝ} (hb : B ≤ B') (h : Fits d a e f B) : Fits (d+1) a' e' g B' := by
  obtain ⟨C,hC,ht⟩ := h
  refine ⟨C.map (reroute (shiftWires d ha he)),?_,by rw [countMap]; exact ht.trans hb⟩
  intro x _ δ
  obtain ⟨b,z,rfl⟩ : ∃ b z, x = prepend b z := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
  rw [hg]
  have H := routeRun _ (shiftInj d ha he) (layout (prepend b z) (fun _ : Fin a' => false) δ)
    C _ _ (hC z trivial (fun j => δ (j.castLE he)))
  rw [overlayEq _ _ _ _ (layoutShift ha he z b δ) (outside ha he z z b δ),
      overlayEq _ _ _ _ (layoutShift ha he (f z) b δ) (outside ha he z (f z) b δ)] at H
  exact H

private lemma lowAdd (n y : ℕ) (b : Bool) (x : W n) :
    addConstMap (n+1) (2*y) (prepend b x) = prepend b (addConstMap n y x) := by
  have h : bitsToNat (prepend b x) + 2*y = Nat.bit b (bitsToNat x + y) := by
    unfold bitsToNat prepend
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero]
    have aux (i : Fin n) : (if x i then 2^i.val * 2 else 0) =
        (if x i then 2^i.val else 0) * 2 := by split <;> simp
    simp_rw [aux, ← Finset.sum_mul]
    cases b <;> simp <;> ring
  unfold addConstMap
  rw [h]
  funext i
  cases i using Fin.cases <;> simp [prepend,natToBits,Nat.testBit_bit_succ]

private lemma prepSnoc (b z : Bool) (x : W d) :
    Fin.snoc (α := fun _ => Bool) (prepend b x) z =
      prepend b (Fin.snoc (α := fun _ => Bool) x z) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [prepend]
  | cast i =>
    rw [Fin.snoc_castSucc]
    cases i using Fin.cases <;> simp [prepend, Fin.castSucc_succ]

private lemma lowCtrl (n y : ℕ) (b : Bool) (x : W (n+1)) :
    ctrlAddConstMap (n+1) (2*y) (prepend b x) = prepend b (ctrlAddConstMap n y x) := by
  obtain ⟨z,c,rfl⟩ : ∃ (z : W n) (c : Bool), x = Fin.snoc (α := fun _ => Bool) z c :=
    ⟨Fin.init x, x (Fin.last n), (Fin.snoc_init_self x).symm⟩
  rw [← prepSnoc]
  simp only [ctrlAddConstMap,Fin.init_snoc,Fin.snoc_last]
  rw [show (if c then 2*y else 0) = 2 * (if c then y else 0) by cases c <;> simp]
  exact (congrArg (fun r : W (n+1) => Fin.snoc (α := fun _ => Bool) r c)
    (lowAdd n (if c then y else 0) b z)).trans (prepSnoc _ _ _)

private lemma extendOdd (a e : ℕ → ℕ) (ha : Monotone a) (he : Monotone e)
    (B D : ℕ → ℝ) (hB : Monotone B) (hD : Monotone D)
    (a' : ℕ → ℕ) (ha' : Monotone a')
    (oddCase : ∀ n y : ℕ, 1 ≤ y → y < 2^n → Odd y →
      Fits n (a n) (e n) (addConstMap n y) (B n) ∧
      Fits (n+1) (a' n) (e n) (ctrlAddConstMap n y) (D n)) :
    ∀ n y : ℕ, 1 ≤ y → y < 2^n →
      Fits n (a n) (e n) (addConstMap n y) (B n) ∧
      Fits (n+1) (a' n) (e n) (ctrlAddConstMap n y) (D n) := by
  intro n
  induction n with
  | zero => intro y hy h; simp at h; omega
  | succ n ih =>
    intro y hy h
    rcases Nat.even_or_odd y with ⟨z,hz⟩|ho
    · rw [← two_mul] at hz
      subst y
      rw [pow_succ] at h
      obtain ⟨hu,hc⟩ := ih z (by omega) (by omega)
      have le := Nat.le_succ n
      exact ⟨liftLow (ha le) (he le) (lowAdd n z) (hB le) hu,
        liftLow (ha' le) (he le) (lowCtrl n z) (hD le) hc⟩
    · exact oddCase _ _ hy h ho

private lemma padCount (hd : 0 < d) (ha : 2 ≤ a) (f : W d → W d)
    (C : List (RGate (d+a+e))) (hc : Computes C (fun _ => True) f) (k : ℕ) :
    ∃ C' : List (RGate (d+a+e)), Computes C' (fun _ => True) f ∧
      toffoliCount C' = toffoliCount C + k := by
  let i := (Fin.natAdd d (⟨0,by omega⟩ : Fin a)).castAdd e
  let j := (Fin.natAdd d (⟨1,by omega⟩ : Fin a)).castAdd e
  let t := ((⟨0,hd⟩ : Fin d).castAdd a).castAdd e
  have hn : i ≠ j ∧ i ≠ t ∧ j ≠ t := by
    refine ⟨?_,?_,?_⟩ <;> intro h <;> have H := congrArg Fin.val h <;>
      simp [i,j,t] at H
    omega
  have hid (x : W d) (δ : W e) :
      (RGate.toffoli i j t).apply (layout x (fun _ : Fin a => false) δ) =
        some (layout x (fun _ : Fin a => false) δ) := by
    rw [RGate.apply, if_pos hn]
    have hi : layout x (fun _ : Fin a => false) δ i = false := by simp only [layout,i,Fin.append_left,Fin.append_right]
    simp [xorWire,hi]
  induction k with
  | zero => exact ⟨C,hc,rfl⟩
  | succ k ih =>
    obtain ⟨L,hL,hk⟩ := ih
    refine ⟨RGate.toffoli i j t :: L,?_,?_⟩
    · intro x hx δ
      simp only [evalCircuit,List.foldl_cons,Option.bind_some,hid]
      exact hL x hx δ
    · unfold toffoliCount at *
      simp [hk,Nat.add_assoc]

private lemma padded (hd : 0 < d) (ha : 2 ≤ a) {f : W d → W d}
    (N : ℕ) {K : ℝ} (hk : 0 ≤ K) (h : Fits d a e f (N + K)) :
    Realizable d a e (fun _ => True) f (fun t => |(t:ℝ) - N| ≤ K) := by
  obtain ⟨C,hc,ht⟩ := h
  obtain ⟨L,hL,hl⟩ := padCount hd ha f C hc (N - toffoliCount C)
  refine ⟨L,hL,?_⟩
  change |(toffoliCount L : ℝ) - N| ≤ K
  rw [hl,abs_le]
  rcases le_total (toffoliCount C) N with hle|hle
  · rw [Nat.add_sub_of_le hle]
    constructor <;> linarith
  · rw [Nat.sub_eq_zero_of_le hle, Nat.add_zero]
    have : (N:ℝ) ≤ toffoliCount C := by exact_mod_cast hle
    constructor <;> linarith

private def logCost (n : ℕ) := 8 * (n:ℝ) * (Real.logb 2 n - 2)
private lemma logMono : Monotone (fun n => max 0 (logCost n)) := by
  intro i j hij
  refine max_le (le_max_left _ _) ?_
  by_cases h : logCost i ≤ 0
  · exact h.trans (le_max_left _ _)
  have hi : 0 < (i:ℝ) := by
    by_contra! hi
    have : (i:ℝ) = 0 := le_antisymm hi (by positivity)
    simp [logCost,this] at h
  have hp : 0 ≤ Real.logb 2 i - 2 := by
    by_contra! hh
    exact h (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh.le)
  apply le_trans _ (le_max_right _ _)
  unfold logCost
  exact mul_le_mul (by gcongr) (by linarith [Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hi (show (i:ℝ) ≤ j by exact_mod_cast hij)]) hp (by positivity)

private lemma logGap (n : ℕ) (hn : 0 < n) : max 0 (logCost n) ≤ logCost n + 64 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine max_le ?_ (by linarith)
  unfold logCost
  by_cases h : (4:ℝ) ≤ n
  · have h2 : 2 ≤ Real.logb 2 n := by
      have h4 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (by norm_num : (0:ℝ)<4) h
      rw [show (4:ℝ) = 2^2 by norm_num,Real.logb_pow,show Real.logb 2 2 = 1 by exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] at h4
      norm_num at h4
      exact h4
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h2)]
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hn')]

private lemma weaken {f : W d → W d} {B B' : ℝ} (h : Fits d a e f B)
    (le : B ≤ B') : Fits d a e f B' := by
  obtain ⟨C,hc,ht⟩ := h
  exact ⟨C,hc,ht.trans le⟩

private lemma sharp {f : W d → W d} {t : ℕ} :
    Fits d a e f t ↔ Realizable d a e (fun _ => True) f (fun k => k ≤ t) := by
  simp [Fits,Realizable]

private lemma linearCost (hd : 0 < d) (ha : 2 ≤ a) {f : W d → W d}
    {K L : ℝ} (hk : 0 ≤ K) (hl : L ≤ K) (p n : ℕ)
    (h : Fits d a e f ((p:ℝ)*n + L)) :
    Realizable d a e (fun _ => True) f (fun t => |(t:ℝ) - p * (n:ℝ)| ≤ K) := by
  have H := padded hd ha (p*n) hk (weaken h (B' := (↑(p*n : ℕ) : ℝ) + K)
    (by push_cast; linarith))
  simpa only [Nat.cast_mul] using H


private lemma sharpOdd (n z : ℕ) (hz : z < 2^n) :
    Realizable (n+2) n 0 (fun _ => True) (compareMap (n+1) (Nat.bit true z)) (fun t => t ≤ n) := by
  let r := dat n (0 : Fin (n+1)).castSucc
  let t := dat n (Fin.last (n+1))
  let x := fun i : Fin n => dat n i.succ.castSucc
  let p := fun j : Fin (n-1) => anc (n+2) (j.castLE (Nat.sub_le n 1))
  have rt : r ≠ t := (datInj n).ne (Fin.castSucc_ne_last _)
  have aux : ∃ C : Circ (n+2+n+0), toffoliCount C ≤ n ∧
      ∀ s : W (n+2+n+0), (∀ j, s (p j) = false) →
      evalCircuit C s = some (xorWire s t (borrow z (s r) (bitsToNat (s ∘ x)))) := by
    cases n with
    | zero =>
      have : z = 0 := by simp at hz; omega
      subst z
      refine ⟨pulse (some r) true t ++ pulse none true t,by simp,?_⟩
      intro s _
      have H := chain (pulseRun (some r) true t (by simp [free,rt]) s)
        (pulseRun none true t (by simp [free]) _)
      rw [H]
      simp [ena,xorWire,borrow,bitsToNat]
      cases s r <;> simp
    | succ m =>
      refine buildCmp m z hz x r t p ?_ ?_ ?_ ?_ rt (fun i j => different _ _)
        (fun j => different _ _) (fun j => different _ _)
      · exact fun i j h => Fin.succ_injective _ (Fin.castSucc_injective _ (datInj _ h))
      · intro i j h
        unfold p at h
        have H := ancInj _ h
        have Hval := congrArg Fin.val H
        exact Fin.ext Hval
      · exact fun i => (datInj _).ne ((Fin.castSucc_injective _).ne (Fin.succ_ne_zero i))
      · exact fun i => (datInj _).ne (Fin.castSucc_ne_last _)
  obtain ⟨C,hc,run⟩ := aux
  refine ⟨C,?_,hc⟩
  intro v _ δ
  let s := start n v δ
  have H := run s (fun j => getAnc v δ _)
  refine H.trans (congrArg some (finishState _ δ _ ?_ ?_))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [compareMap,Fin.snoc_last]
      change xorWire s t _ t = _
      rw [xorAt,valStep,show s t = v (Fin.last _) from getData n v δ _,
        show s r = Fin.init v 0 from getData n v δ _,
        show s ∘ x = fun i : Fin n => Fin.init v i.succ from funext fun i => getData n v δ _]
      cases Fin.init v 0 <;> simp [borrow] <;> omega
    | cast i =>
      rw [xorAway _ _ ((datInj n).ne (Fin.castSucc_ne_last i)),compareMap,Fin.snoc_castSucc]
      exact getData _ _ _ _
  · intro j
    rw [xorAway _ _ (Ne.symm (different _ _))]
    exact getAnc _ _ _

private lemma sharpAll (n c : ℕ) (hc : 1 ≤ c) (hn : c < 2^n) :
    Realizable (n+1) (n-1) 0 (fun _ => True) (compareMap n c) (fun t => t ≤ n-1) := by
  induction n generalizing c with
  | zero => simp at hn; omega
  | succ n ih =>
    rw [pow_succ] at hn
    rcases Nat.even_or_odd c with ⟨z,hz⟩|⟨z,hz⟩
    · rw [← two_mul] at hz
      subst c
      apply sharp.mp
      refine liftLow (by omega : n-1 ≤ n+1-1) (le_refl 0) ?_
        (Nat.cast_le.mpr (by omega)) (sharp.mpr (ih z (by omega) (by omega)))
      intro b x
      obtain ⟨u,t,rfl⟩ : ∃ (u : W n) (t : Bool), x = Fin.snoc (α := fun _ => Bool) u t :=
        ⟨Fin.init x, x (Fin.last n), (Fin.snoc_init_self x).symm⟩
      rw [← prepSnoc]
      simp only [compareMap,Fin.init_snoc,Fin.snoc_last,← prepSnoc]
      have eq : (bitsToNat (prepend b u) < 2*z) ↔ bitsToNat u < z := by
        rw [valStep]
        have e : (fun i : Fin n => prepend b u i.succ) = u := by funext i; simp [prepend]
        rw [e]; cases prepend b u 0 <;> simp <;> omega
      simp [eq]
    · subst c
      simpa using sharpOdd n z (by omega)
theorem solution :
    ∃ K : ℝ, ∀ n c : ℕ, 1 ≤ c → c < 2 ^ n →
      Realizable (n + 1) (n - 1) 0 (fun _ => True) (compareMap n c) (fun t => t ≤ n - 1) ∧
      Realizable (n + 1) (logStar n) 0 (fun _ => True) (compareMap n c) (fun t => t ≤ 3 * n) ∧
      Realizable (n + 1) 3 0 (fun _ => True) (compareMap n c)
        (fun t => |(t : ℝ) - 8 * n| ≤ K) ∧
      Realizable (n + 1) 0 1 (fun _ => True) (compareMap n c)
        (fun t => (t : ℝ) ≤ 16 * n * (Real.logb 2 n - 2) + K) := by
  obtain ⟨U,hU⟩ := odd_add_three_clean
  obtain ⟨L,hL⟩ := odd_add_one_dirty
  let V := max 0 U
  let M := max 0 L
  let K := 2*V + 2*M + 128
  have hv : 0 ≤ V := le_max_left _ _
  have hm : 0 ≤ M := le_max_left _ _
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,?_⟩
  intro n c hc hn
  have hn0 : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    simp [hz] at hn
    omega
  refine ⟨sharpAll n c hc hn,compare_logstar n c hc hn,?_,?_⟩
  · have H := compare_from_controlled_adders n 3 0 (4*n + V) (by positivity) (by
      intro i y hi hy hyi
      have A := (extendOdd (fun _ => 3) (fun _ => 0) monotone_const monotone_const
        (fun j => 4*j + U) (fun j => 4*j + U) (by intro k j h; dsimp; gcongr)
        (by intro k j h; dsimp; gcongr) (fun _ => 3) monotone_const hU i y hy hyi).2
      exact weaken A (by have hu : U ≤ V := le_max_right _ _; gcongr)) c hc hn
    have hpad := padded (Nat.succ_pos n) (by decide : 2 ≤ 3) (8*n) hk
      (weaken H (B' := (↑(8*n : ℕ) : ℝ) + K) (by push_cast; unfold K; linarith))
    simpa using hpad
  · have ml : Monotone (fun i => max 0 (logCost i) + L) :=
      fun i j hij => add_le_add_left (logMono hij) _
    have H := compare_from_controlled_adders n 0 1 (max 0 (logCost n) + M)
      (add_nonneg (le_max_left _ _) hm) (by
      intro i y hi hy hyi
      have A := (extendOdd (fun _ => 0) (fun _ => 1) monotone_const monotone_const
        _ _ ml ml (fun _ => 0) monotone_const (by
          intro j z hz hj ho
          obtain ⟨u,v⟩ := hL j z hz hj ho
          have h : logCost j + L ≤ max 0 (logCost j) + L := by gcongr; exact le_max_right _ _
          exact ⟨weaken u h, weaken v h⟩) i y hy hyi).2
      exact weaken A ((ml hi).trans (by dsimp; gcongr; exact le_max_right _ _))) c hc hn
    apply weaken H
    have hg := logGap n hn0
    unfold logCost at *
    unfold K
    linarith
