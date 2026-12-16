-- Prove2me | solution 1 for DenserPlanarSC.odd_add_low_toffoli
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T03:51:35.190606+00:00
-- url     : https://prove2.me/submissions/5f28f765-8cfc-4bef-8a72-590ea2ae985f

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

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

private def ans (n y : ℕ) (c r : Bool) (v : W n) :=
  natToBits n (bitsToNat v + (if c then y else 0) + r.toNat)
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

private lemma decompose (a c k r : Bool) (X z : ℕ) :
    Nat.bit a X + (if c then Nat.bit k z else 0) + r.toNat =
      Nat.bit (a ^^ (r ^^ (k && c)))
        (X + (if c then z else 0) + (maj a r (k && c)).toNat) := by
  cases a <;> cases c <;> cases k <;> cases r <;> simp [maj] <;> omega

private lemma ansLow (k c r : Bool) (z : ℕ) (v : W (n+1)) :
    ans (n+1) (Nat.bit k z) c r v 0 = (v 0 ^^ (r ^^ (k && c))) := by
  unfold ans natToBits
  rw [valStep,decompose]
  exact Nat.testBit_bit_zero _ _

private lemma ansHigh (k c r : Bool) (z : ℕ) (v : W (n+1)) (i : Fin n) :
    ans (n+1) (Nat.bit k z) c r v i.succ =
      ans n z c (maj (v 0) r (k && c)) (fun j : Fin n => v j.succ) i := by
  unfold ans natToBits
  rw [valStep,decompose]
  exact Nat.testBit_bit_succ _ _ _

private structure Valid (m : Mode w) (r : Fin w) (x : Fin n → Fin w)
    (p : Fin (n-2) → Fin w) : Prop where
  xi : Function.Injective x
  pi : Function.Injective p
  xr : ∀ i, x i ≠ r
  pr : ∀ i, p i ≠ r
  xp : ∀ i j, x i ≠ p j
  fx : ∀ i, free m (x i)
  fp : ∀ j, free m (p j)

private def Works (m : Mode w) (r : Fin w) (x : Fin n → Fin w)
    (p : Fin (n-2) → Fin w) (y : ℕ) (C : Circ w) :=
  ∀ s : W w, (∀ j, s (p j) = false) → ∃ u : W w, evalCircuit C s = some u ∧
    (∀ i, u (x i) = ans n y (ena m s) (s r) (s ∘ x) i) ∧
    ∀ j, (∀ i, j ≠ x i) → u j = s j

private lemma recursiveStep {m : Mode w} {r : Fin w} {x : Fin (n+3) → Fin w}
    {p : Fin (n+1) → Fin w} (h : Valid m r x p)
    (k : Bool) (z : ℕ) (hr : k = true → free m r) (L : Circ w)
    (hl : Works m (p 0) (fun i : Fin (n+2) => x i.succ)
      (fun i : Fin n => p i.succ) z L) :
    Works m r x p (Nat.bit k z)
      (forward m k (x 0) r (p 0) ++ L ++ eraseCarry m k (x 0) r (p 0) ++
        sumGate m k (x 0) r) := by
  intro s hs
  have safe : Safe m k (x 0) r (p 0) :=
    ⟨h.xr _,h.xp _ _,Ne.symm (h.pr _),h.fx _,hr,h.fp _⟩
  let B := maj (s (x 0)) (s r) (k && ena m s)
  let u := xorWire s (p 0) B
  have ut : u (p 0) = B := by simp [u,hs]
  have uo (j) (hj : j ≠ p 0) : u j = s j := xorAway _ _ hj
  have clean (i : Fin n) : u (p i.succ) = false := by
    rw [uo _ (h.pi.ne (Fin.succ_ne_zero i)),hs]
  obtain ⟨v,hv,high,rest⟩ := hl u clean
  have unchanged (j : Fin w) (hj : ∀ i : Fin (n+2), j ≠ x i.succ) (hj' : j ≠ p 0) :
      v j = s j := (rest j hj).trans (uo j hj')
  have vx := unchanged (x 0) (fun i => h.xi.ne (Ne.symm (Fin.succ_ne_zero i))) (h.xp _ _)
  have vr := unchanged r (fun i => Ne.symm (h.xr _)) (Ne.symm (h.pr _))
  have vt : v (p 0) = B := (rest _ (fun i => Ne.symm (h.xp _ _))).trans ut
  have ve : ena m v = ena m s := by
    cases m with
    | none => rfl
    | some c =>
      exact unchanged c (fun i => by simpa [free] using h.fx i.succ)
        (by simpa [free] using h.fp (0 : Fin (n+1)))
  let q := Function.update v (p 0) false
  have erase : evalCircuit (eraseCarry m k (x 0) r (p 0)) v = some q :=
    eraseRun safe v (by rw [vx,vr,ve]; exact vt)
  have qo (j) (hj : j ≠ p 0) : q j = v j := Function.update_of_ne hj _ _
  have qe : ena m q = ena m s := by
    refine Eq.trans ?_ ve
    cases m with
    | none => rfl
    | some c => exact qo c (by simpa [free] using h.fp (0 : Fin (n+1)))
  refine ⟨_,chain (chain (chain (forwardRun safe s) hv) erase)
    (sumRun m k (x 0) r (h.fx _) (h.xr _) q),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [xorAt,qo _ (h.xp _ _),qo _ (Ne.symm (h.pr _)),vx,vr,qe,ansLow]
      rfl
    | succ i =>
      have xx : u ∘ (fun j : Fin (n+2) => x j.succ) =
          (fun j : Fin (n+2) => s (x j.succ)) := funext fun j => uo _ (h.xp _ _)
      have eu : ena m u = ena m s := enaXor (h.fp _) _ _
      rw [xorAway _ _ (h.xi.ne (Fin.succ_ne_zero i)),qo _ (h.xp _ _),ansHigh]
      have H := high i
      rw [xx,eu,ut] at H
      exact H
  · intro j hj
    rw [xorAway _ _ (hj 0)]
    by_cases h0 : j = p 0
    · subst j; simp [q,hs]
    rw [qo j h0]
    exact unchanged _ (fun i => hj i.succ) h0

private lemma twoStep {m : Mode w} {r : Fin w} {x : Fin 2 → Fin w}
    {p : Fin 0 → Fin w} (h : Valid m r x p) (k l : Bool) (z : ℕ)
    (hr : k = true → free m r) :
    Works m r x p (Nat.bit k (Nat.bit l z))
      (forward m k (x 0) r (x 1) ++ pulse m l (x 1) ++ sumGate m k (x 0) r) := by
  intro s _
  have safe : Safe m k (x 0) r (x 1) :=
    ⟨h.xr _,h.xi.ne (by decide),Ne.symm (h.xr _),h.fx _,hr,h.fx _⟩
  have H := chain (forwardRun safe s) (pulseRun m l (x 1) (fun _ => h.fx _) _)
  rw [enaXor (h.fx _)] at H
  refine ⟨_,chain H (sumRun m k (x 0) r (h.fx _) (h.xr _) _),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [xorAt,ansLow,enaXor (h.fx _),enaXor (h.fx _)]
      simp only [xorAway _ _ safe.xt,xorAway _ _ safe.rt,Function.comp_apply]
    | succ i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [ansHigh,ansLow,show (0 : Fin 1).succ = 1 by rfl,
        xorAway _ _ (Ne.symm safe.xt),xorAt,xorAt,Bool.xor_assoc]
      rfl
  · intro j hj
    rw [xorAway _ _ (hj 0),xorAway _ _ (hj 1),xorAway _ _ (hj 1)]

private lemma build (n : ℕ) (m : Mode w) (r : Fin w) (x : Fin n → Fin w)
    (p : Fin (n-2) → Fin w) (h : Valid m r x p) (y : ℕ)
    (hr : y.testBit 0 = true → free m r) :
    ∃ C : Circ w, toffoliCount C ≤ n-1 ∧ Works m r x p y C := by
  induction n generalizing r y with
  | zero =>
    refine ⟨[],Nat.zero_le _,fun s _ => ⟨s,rfl,?_,fun _ _ => rfl⟩⟩
    intro i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨k,z,rfl⟩ := splitNat y
    rw [Nat.testBit_bit_zero] at hr
    cases n with
    | zero =>
      refine ⟨sumGate m k (x 0) r,by simp,?_⟩
      intro s _
      refine ⟨_,sumRun m k (x 0) r (h.fx _) (h.xr _) s,?_,fun j hj => xorAway _ _ (hj 0)⟩
      intro i
      rw [show i = 0 by omega,xorAt,ansLow]
      rfl
    | succ n =>
      cases n with
      | zero =>
        obtain ⟨l,q,rfl⟩ := splitNat z
        exact ⟨_,by simp, twoStep h k l q hr⟩
      | succ n =>
        let t := p (0 : Fin (n+1))
        let X := fun i : Fin (n+2) => x i.succ
        let P := fun i : Fin n => p i.succ
        have h' : Valid m t X P := by
          refine ⟨fun _ _ hh => Fin.succ_injective _ (h.xi hh),
            fun _ _ hh => Fin.succ_injective _ (h.pi hh),fun i => h.xp _ _,
            fun i => h.pi.ne (Fin.succ_ne_zero i),fun i j => h.xp _ _,
            fun i => h.fx _,fun j => h.fp _⟩
        obtain ⟨L,hl,hw⟩ := ih t X P h' z (fun _ => h.fp (0 : Fin (n+1)))
        refine ⟨_,?_,recursiveStep h k z hr L hw⟩
        simp only [countApp,forwardCost,eraseCost,sumCost]
        omega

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

private lemma ordinary (n z : ℕ) :
    Realizable (n+1) (n-2) 0 (fun _ => True) (addConstMap (n+1) (2*z+1))
      (fun t => t ≤ n-1) := by
  let a := n-2
  let r := dat a (0 : Fin (n+1))
  let x := fun i : Fin n => dat a i.succ
  let p := fun j : Fin (n-2) => anc (n+1) j
  have h : Valid none r x p :=
    ⟨fun _ _ he => Fin.succ_injective _ (datInj a he),ancInj _,
     fun i => (datInj a).ne (Fin.succ_ne_zero i),
     fun j => Ne.symm (different _ _),fun i j => different _ _,
     fun _ => by simp [free],fun _ => by simp [free]⟩
  obtain ⟨C,hc,hw⟩ := build n none r x p h z (by simp [free])
  refine ⟨C ++ [.not r],?_,?_⟩
  · intro v _ δ
    let s := start a v δ
    obtain ⟨u,hu,hx,ho⟩ := hw s (fun j => getAnc v δ j)
    have hr : u r = v 0 := (ho r (fun i => Ne.symm (h.xr i))).trans (getData a v δ _)
    have hh : evalCircuit [.not r] u = some (xorWire u r true) := rfl
    refine (chain hu hh).trans (congrArg some (finishState _ δ _ ?_ ?_))
    · intro i
      have eq : addConstMap (n+1) (2*z+1) v = ans (n+1) (Nat.bit true z) true false v := by
        simp [addConstMap,ans]
      rw [eq]
      cases i using Fin.cases with
      | zero =>
        change xorWire u r true r = _
        rw [xorAt,hr,ansLow]; simp
      | succ i =>
        change xorWire u r true (x i) = _
        rw [xorAway _ _ (h.xr _),hx,ansHigh]
        have hs : s ∘ x = fun i : Fin n => v i.succ := funext fun i => getData a v δ _
        have H : maj (v 0) false (true && true) = v 0 := by cases v 0 <;> rfl
        rw [hs,H,show s r = v 0 from getData a v δ 0]
        rfl
    · intro j
      rw [xorAway _ _ (Ne.symm (different _ _)),ho _ (fun i => Ne.symm (different _ _))]
      exact getAnc _ _ _
  · rw [countApp,show toffoliCount [RGate.not r] = 0 by rfl,Nat.add_zero]
    exact hc

private lemma controlled (n z : ℕ) :
    Realizable (n+1) (n-1) 0 (fun _ => True) (ctrlAddConstMap n (2*z+1))
      (fun t => t ≤ n-1) := by
  let a := n-1
  have le : n-2 ≤ a := by unfold a; omega
  let r := dat a (Fin.last n)
  let x := fun i : Fin n => dat a i.castSucc
  let p := fun j : Fin (n-2) => anc (n+1) (j.castLE le)
  have xr (i) : x i ≠ r := (datInj a).ne (Fin.castSucc_ne_last i)
  have pr (j) : p j ≠ r := Ne.symm (different _ _)
  have h : Valid (some r) r x p := by
    refine ⟨fun _ _ he => Fin.castSucc_injective _ (datInj a he),?_,xr,pr,
      fun i j => different _ _,fun i => ?_,fun j => ?_⟩
    · intro i j he
      have H : i.castLE le = j.castLE le := ancInj (n+1) he
      have Hval := congrArg Fin.val H
      exact Fin.ext Hval
    · simpa [free] using Ne.symm (xr i)
    · simpa [free] using Ne.symm (pr j)
  obtain ⟨C,hc,hw⟩ := build n (some r) r x p h (Nat.bit false z) (by simp)
  refine ⟨C,?_,hc⟩
  intro v _ δ
  let s := start a v δ
  obtain ⟨u,hu,hx,ho⟩ := hw s (fun j => getAnc v δ (j.castLE le))
  refine hu.trans (congrArg some (finishState _ δ _ ?_ ?_))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [ctrlAddConstMap,Fin.snoc_last]
      exact (ho r (fun j => Ne.symm (xr j))).trans (getData a v δ _)
    | cast i =>
      rw [ctrlAddConstMap,Fin.snoc_castSucc]
      change u (x i) = _
      rw [hx,show s ∘ x = Fin.init v from funext fun j => getData a v δ _]
      change ans n _ (s r) (s r) _ _ = _
      rw [show s r = v (Fin.last n) from getData a v δ _,ans]
      cases v (Fin.last n) <;> simp [Nat.add_assoc]
  · intro j
    rw [ho _ (fun i => Ne.symm (different _ _))]
    exact getAnc _ _ _
theorem solution :
    ∀ n y : ℕ, 1 ≤ y → y < 2 ^ n → Odd y →
      Realizable n (n - 3) 0 (fun _ => True) (addConstMap n y)
        (fun t => t ≤ n - 2) ∧
      Realizable (n + 1) (n - 1) 0 (fun _ => True) (ctrlAddConstMap n y)
        (fun t => t ≤ n - 1) := by
  intro n y hy hn h
  obtain ⟨z,rfl⟩ := h
  refine ⟨?_,controlled n z⟩
  cases n with
  | zero => simp at hn
  | succ n => exact ordinary n z
