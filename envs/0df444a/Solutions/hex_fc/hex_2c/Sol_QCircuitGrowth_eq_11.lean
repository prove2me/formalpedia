-- Prove2me | solution 1 for QCircuitGrowth.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:04:44.696773+00:00
-- url     : https://prove2.me/submissions/431972ec-3c5e-4f5b-a75e-80874206542e

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension
import Definitions.hex_d0.hex_b7.Def_QCircuitGrowth_Rank
import Theorems.hex_53.hex_9e.Thm_QCircuitGrowth_sec2_zero_set_null

open MeasureTheory

open QCircuitGrowth

namespace E11

open Matrix

/-! ### Polynomial maps in real coordinates -/

section Poly

variable {n : ℕ}

/-- `f` is a polynomial map: every real coordinate of `f x` is a real polynomial in the
coordinates `crd x`. -/
def IsPolyMat {X σ : Type} (crd : X → σ → ℝ) (f : X → MatN n) : Prop :=
  ∃ P : Qubits n × Qubits n × Bool → MvPolynomial σ ℝ,
    ∀ x c, MvPolynomial.eval (crd x) (P c) = realCoord (f x) c

lemma isPolyMat_one {X σ : Type} (crd : X → σ → ℝ) : IsPolyMat (n := n) crd (fun _ => 1) :=
  ⟨fun c => MvPolynomial.C (realCoord (1 : MatN n) c), fun x c => by simp⟩

lemma isPolyMat_mul {X σ : Type} {crd : X → σ → ℝ} {f g : X → MatN n}
    (hf : IsPolyMat crd f) (hg : IsPolyMat crd g) :
    IsPolyMat crd (fun x => f x * g x) := by
  obtain ⟨Pf, hPf⟩ := hf
  obtain ⟨Pg, hPg⟩ := hg
  refine ⟨fun c => if c.2.2 then
      ∑ k, (Pf (c.1, k, false) * Pg (k, c.2.1, true) + Pf (c.1, k, true) * Pg (k, c.2.1, false))
    else
      ∑ k, (Pf (c.1, k, false) * Pg (k, c.2.1, false) - Pf (c.1, k, true) * Pg (k, c.2.1, true)),
    fun x c => ?_⟩
  obtain ⟨a, b, s⟩ := c
  cases s
  · simp only [Bool.false_eq_true, if_false, map_sum, map_sub, map_mul, hPf, hPg, realCoord,
      if_true, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
  · simp only [if_true, map_sum, map_add, map_mul, hPf, hPg, realCoord, Bool.false_eq_true,
      if_false, Matrix.mul_apply, Complex.im_sum, Complex.mul_im]

lemma isPolyMat_prod {X σ : Type} {crd : X → σ → ℝ} {L : ℕ} (f : Fin L → X → MatN n)
    (hf : ∀ l, IsPolyMat crd (f l)) :
    IsPolyMat crd (fun x => (List.ofFn fun l => f l x).prod) := by
  induction L with
  | zero => simpa using isPolyMat_one crd
  | succ L ih =>
    have h := isPolyMat_mul (hf 0) (ih (fun l => f l.succ) (fun l => hf l.succ))
    simpa [List.ofFn_succ, List.prod_cons] using h

lemma isPolyMat_embed {X : Type} {m : ℕ} (crd : X → Fin m × Fin 4 × Fin 4 × Bool → ℝ)
    (M : X → Fin m → Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ x t a b, crd x (t, a, b, false) = (M x t a b).re ∧ crd x (t, a, b, true) = (M x t a b).im)
    (i j : Fin n) (t : Fin m) : IsPolyMat crd (fun x => embed i j (M x t)) := by
  refine ⟨fun c => if ∀ l, l ≠ i → l ≠ j → c.1 l = c.2.1 l then
      MvPolynomial.X (t, enc (c.1 i) (c.1 j), enc (c.2.1 i) (c.2.1 j), c.2.2) else 0,
    fun x c => ?_⟩
  obtain ⟨a, b, s⟩ := c
  simp only [realCoord, embed, Matrix.of_apply]
  cases s <;> split_ifs <;> simp_all

lemma isPolyMat_constructMat {X : Type} (B : Architecture n) (k : ℕ)
    (crd : X → Fin (k * B.size) × Fin 4 × Fin 4 × Bool → ℝ)
    (M : X → Fin (k * B.size) → Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ x t a b, crd x (t, a, b, false) = (M x t a b).re ∧ crd x (t, a, b, true) = (M x t a b).im) :
    IsPolyMat crd (fun x => constructMat B k (M x)) := by
  unfold constructMat blockMat
  apply isPolyMat_prod
  intro j
  apply isPolyMat_prod
  intro t
  exact isPolyMat_embed crd M hM _ _ _

lemma isPolyMat_F (B : Architecture n) (k : ℕ) : IsPolyMat configCoord (F B k) :=
  isPolyMat_constructMat B k configCoord (fun x i => (x i : Matrix (Fin 4) (Fin 4) ℂ))
    (fun x t a b => by simp [configCoord])

lemma eval_bind₁' {σ τ : Type} (g : τ → ℝ) (h : σ → MvPolynomial τ ℝ) (φ : MvPolynomial σ ℝ) :
    MvPolynomial.eval g (MvPolynomial.bind₁ h φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval g (h i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

end Poly

lemma mem_vanishing {n : ℕ} (A : Set (MatN n)) (p : MvPolynomial (Qubits n × Qubits n × Bool) ℝ) :
    p ∈ vanishing A ↔ ∀ a ∈ A, MvPolynomial.eval (realCoord a) p = 0 := by
  unfold vanishing
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h a ha
    exact h _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

lemma dimSet_le_of_vanishing_le {n : ℕ} {A A' : Set (MatN n)} (h : vanishing A ≤ vanishing A') :
    dimSet A' ≤ dimSet A :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

/-! ### Part (c): preimages of subdimensional sets are null -/

lemma partC {n : ℕ} (B : Architecture n) (k s : ℕ) (hlt : dimU n s < dimB B k) :
    haarProd (k * B.size) (F B k ⁻¹' U n s) = 0 := by
  have hex : ∃ p ∈ vanishing (U n s), ∃ x₀, MvPolynomial.eval (realCoord (F B k x₀)) p ≠ 0 := by
    by_contra hc
    push Not at hc
    have hle : vanishing (U n s) ≤ vanishing (UB B k) := by
      intro p hp
      rw [mem_vanishing]
      rintro _ ⟨x, rfl⟩
      exact hc p hp x
    exact absurd (dimSet_le_of_vanishing_le hle) (not_le.2 hlt)
  obtain ⟨p, hp, x₀, hx₀⟩ := hex
  obtain ⟨P, hP⟩ := isPolyMat_F B k
  have key : ∀ x, MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ P p) =
      MvPolynomial.eval (realCoord (F B k x)) p := by
    intro x
    rw [eval_bind₁', show (fun c => MvPolynomial.eval (configCoord x) (P c)) =
      realCoord (F B k x) from funext (hP x)]
  have hnull := sec2_zero_set_null (k * B.size) (MvPolynomial.bind₁ P p)
    ⟨x₀, by rw [key]; exact hx₀⟩
  apply measure_mono_null _ hnull
  intro x hx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
  rw [key]
  exact (mem_vanishing _ p).mp hp _ hx

/-! ### Derivatives of polynomial maps -/

lemma hasFDerivAt_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : Type} [Fintype σ]
    [DecidableEq σ] (ℓ : σ → E →L[ℝ] ℝ) (Q : MvPolynomial σ ℝ) (y : E) :
    HasFDerivAt (fun y => MvPolynomial.eval (fun c => ℓ c y) Q)
      (∑ c, MvPolynomial.eval (fun c => ℓ c y) (MvPolynomial.pderiv c Q) • ℓ c) y := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul,
      Finset.sum_const_zero]
    exact hasFDerivAt_const a y
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p c hp =>
    have h := hp.mul (ℓ c).hasFDerivAt
    have hfun : (fun y => MvPolynomial.eval (fun c => ℓ c y) (p * MvPolynomial.X c)) =
        fun y => MvPolynomial.eval (fun c => ℓ c y) p * ℓ c y := by
      funext y; simp
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul, Derivation.leibniz, MvPolynomial.pderiv_X,
      map_add, map_mul, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    simp only [apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_zero, ite_mul,
      zero_mul, one_mul, mul_ite, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum,
      mul_assoc]

/-! ### Coordinates and the derivative of the construction map -/

section Flat

variable {m : ℕ}

/-- Real coordinates of a tuple of `4 × 4` complex matrices (given entrywise). -/
noncomputable def flatCoord (y : Fin m → Fin 4 → Fin 4 → ℂ) : Fin m × Fin 4 × Fin 4 × Bool → ℝ :=
  fun c => if c.2.2.2 then (y c.1 c.2.1 c.2.2.1).im else (y c.1 c.2.1 c.2.2.1).re

lemma flatCoord_configFlat (x : Config m) : flatCoord (configFlat x) = configCoord x := by
  funext c
  simp [flatCoord, configFlat, configCoord]

/-- The coordinate functionals of `flatCoord`, as continuous real-linear maps. -/
noncomputable def crdCLM (c : Fin m × Fin 4 × Fin 4 × Bool) :
    (Fin m → Fin 4 → Fin 4 → ℂ) →L[ℝ] ℝ :=
  let p1 : (Fin m → Fin 4 → Fin 4 → ℂ) →L[ℝ] (Fin 4 → Fin 4 → ℂ) := ContinuousLinearMap.proj c.1
  let p2 : (Fin 4 → Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) := ContinuousLinearMap.proj c.2.1
  let p3 : (Fin 4 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj c.2.2.1
  (if c.2.2.2 then Complex.imCLM else Complex.reCLM).comp (p3.comp (p2.comp p1))

lemma crdCLM_apply (c : Fin m × Fin 4 × Fin 4 × Bool) (y : Fin m → Fin 4 → Fin 4 → ℂ) :
    crdCLM c y = flatCoord y c := by
  obtain ⟨t, a, b, s⟩ := c
  cases s <;> simp [crdCLM, flatCoord]

end Flat

/-- The real coordinate functionals of `n`-qubit matrices. -/
noncomputable def outCLM {n : ℕ} (o : Qubits n × Qubits n × Bool) :
    (Qubits n → Qubits n → ℂ) →L[ℝ] ℝ :=
  let p1 : (Qubits n → Qubits n → ℂ) →L[ℝ] (Qubits n → ℂ) := ContinuousLinearMap.proj o.1
  let p2 : (Qubits n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj o.2.1
  (if o.2.2 then Complex.imCLM else Complex.reCLM).comp (p2.comp p1)

lemma outCLM_apply {n : ℕ} (o : Qubits n × Qubits n × Bool) (A : Qubits n → Qubits n → ℂ) :
    outCLM o A = realCoord (n := n) A o := by
  obtain ⟨a, b, s⟩ := o
  cases s <;> simp [outCLM, realCoord]

lemma isPolyMat_flat {n : ℕ} (B : Architecture n) (k : ℕ) :
    IsPolyMat (flatCoord (m := k * B.size)) (constructFlat B k) :=
  isPolyMat_constructMat B k flatCoord (fun y i => Matrix.of (y i))
    (fun y t a b => by simp [flatCoord])

lemma realCoord_fderiv {n : ℕ} (B : Architecture n) (k : ℕ)
    (P : Qubits n × Qubits n × Bool → MvPolynomial (Fin (k * B.size) × Fin 4 × Fin 4 × Bool) ℝ)
    (hP : ∀ y o, MvPolynomial.eval (flatCoord y) (P o) = realCoord (n := n) (constructFlat B k y) o)
    (y v : Fin (k * B.size) → Fin 4 → Fin 4 → ℂ) (o : Qubits n × Qubits n × Bool) :
    realCoord (n := n) (fderiv ℝ (constructFlat B k) y v) o =
      ∑ c, MvPolynomial.eval (flatCoord y) (MvPolynomial.pderiv c (P o)) * flatCoord v c := by
  classical
  have hfo : ∀ o, HasFDerivAt (fun y => realCoord (n := n) (constructFlat B k y) o)
      (∑ c, MvPolynomial.eval (flatCoord y) (MvPolynomial.pderiv c (P o)) • crdCLM c) y := by
    intro o
    have h := hasFDerivAt_eval crdCLM (P o) y
    have e1 : (fun c => crdCLM c y) = flatCoord y := funext fun c => crdCLM_apply c y
    have e2 : (fun y' => MvPolynomial.eval (fun c => crdCLM c y') (P o)) =
        fun y' => realCoord (n := n) (constructFlat B k y') o := by
      funext y'
      rw [show (fun c => crdCLM c y') = flatCoord y' from funext fun c => crdCLM_apply c y', hP]
    rw [e2, e1] at h
    exact h
  have hdiff : DifferentiableAt ℝ (constructFlat B k) y := by
    rw [differentiableAt_pi]
    intro a
    rw [differentiableAt_pi]
    intro b
    have hre := (hfo (a, b, false)).differentiableAt
    have him := (hfo (a, b, true)).differentiableAt
    have e : (fun y => constructFlat B k y a b) = fun y =>
        ((realCoord (n := n) (constructFlat B k y) (a, b, false) : ℝ) : ℂ) +
          ((realCoord (n := n) (constructFlat B k y) (a, b, true) : ℝ) : ℂ) * Complex.I := by
      funext y
      apply Complex.ext <;> simp [realCoord]
    rw [e]
    exact ((Complex.ofRealCLM.differentiableAt.comp y hre).add
      ((Complex.ofRealCLM.differentiableAt.comp y him).mul_const Complex.I))
  have h1 := (outCLM o).hasFDerivAt.comp y hdiff.hasFDerivAt
  have h2 : HasFDerivAt ((outCLM o) ∘ constructFlat B k)
      (∑ c, MvPolynomial.eval (flatCoord y) (MvPolynomial.pderiv c (P o)) • crdCLM c) y := by
    have e : ((outCLM o) ∘ constructFlat B k) =
        fun y => realCoord (n := n) (constructFlat B k y) o := by
      funext y; simp [outCLM_apply]
    rw [e]; exact hfo o
  have h3 := congrArg (fun L => L v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, outCLM_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, crdCLM_apply] at h3
  exact h3

/-! ### Real polynomial functions on `SU(4)^m` -/

section PolyR

variable {m : ℕ}

/-- `f` is a real polynomial in the real coordinates of `x ∈ SU(4)^m`. -/
def IsPolyR (f : Config m → ℝ) : Prop :=
  ∃ Q : MvPolynomial (Fin m × Fin 4 × Fin 4 × Bool) ℝ, ∀ x, f x = MvPolynomial.eval (configCoord x) Q

lemma IsPolyR.const (c : ℝ) : IsPolyR (m := m) (fun _ => c) := ⟨MvPolynomial.C c, fun x => by simp⟩

lemma IsPolyR.add {f g : Config m → ℝ} (hf : IsPolyR f) (hg : IsPolyR g) :
    IsPolyR (fun x => f x + g x) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun x => by simp [hP, hQ]⟩

lemma IsPolyR.mul {f g : Config m → ℝ} (hf : IsPolyR f) (hg : IsPolyR g) :
    IsPolyR (fun x => f x * g x) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun x => by simp [hP, hQ]⟩

lemma IsPolyR.sub {f g : Config m → ℝ} (hf : IsPolyR f) (hg : IsPolyR g) :
    IsPolyR (fun x => f x - g x) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P - Q, fun x => by simp [hP, hQ]⟩

lemma IsPolyR.sum {ι : Type} (s : Finset ι) (f : ι → Config m → ℝ) (hf : ∀ i, IsPolyR (f i)) :
    IsPolyR (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyR.const (m := m) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

lemma IsPolyR.evalPoly (Q : MvPolynomial (Fin m × Fin 4 × Fin 4 × Bool) ℝ) :
    IsPolyR (fun x => MvPolynomial.eval (configCoord x) Q) := ⟨Q, fun _ => rfl⟩

/-- Complex version. -/
def IsPolyC (f : Config m → ℂ) : Prop := IsPolyR (fun x => (f x).re) ∧ IsPolyR (fun x => (f x).im)

lemma IsPolyC.const (c : ℂ) : IsPolyC (m := m) (fun _ => c) := ⟨IsPolyR.const _, IsPolyR.const _⟩

lemma IsPolyC.add {f g : Config m → ℂ} (hf : IsPolyC f) (hg : IsPolyC g) :
    IsPolyC (fun x => f x + g x) :=
  ⟨by simpa using hf.1.add hg.1, by simpa using hf.2.add hg.2⟩

lemma IsPolyC.mul {f g : Config m → ℂ} (hf : IsPolyC f) (hg : IsPolyC g) :
    IsPolyC (fun x => f x * g x) :=
  ⟨by simpa [Complex.mul_re] using (hf.1.mul hg.1).sub (hf.2.mul hg.2),
   by simpa [Complex.mul_im] using (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

lemma IsPolyC.sum {ι : Type} (s : Finset ι) (f : ι → Config m → ℂ) (hf : ∀ i, IsPolyC (f i)) :
    IsPolyC (fun x => ∑ i ∈ s, f i x) :=
  ⟨by simpa [Complex.re_sum] using IsPolyR.sum s (fun i x => (f i x).re) (fun i => (hf i).1),
   by simpa [Complex.im_sum] using IsPolyR.sum s (fun i x => (f i x).im) (fun i => (hf i).2)⟩

lemma IsPolyC.entry (t : Fin m) (a b : Fin 4) :
    IsPolyC (fun x : Config m => ((x t : SU4) : Matrix (Fin 4) (Fin 4) ℂ) a b) :=
  ⟨⟨MvPolynomial.X (t, a, b, false), fun x => by simp [configCoord]⟩,
   ⟨MvPolynomial.X (t, a, b, true), fun x => by simp [configCoord]⟩⟩

end PolyR

/-! ### Gram determinants -/

section Gram

variable {n : ℕ}

/-- The real inner product of `n`-qubit matrices (sum over all real coordinates). -/
noncomputable def ip (A B : Qubits n → Qubits n → ℂ) : ℝ :=
  ∑ o : Qubits n × Qubits n × Bool, outCLM o A * outCLM o B

lemma ip_sum_left {r : ℕ} (c : Fin r → ℝ) (w : Fin r → (Qubits n → Qubits n → ℂ))
    (B : Qubits n → Qubits n → ℂ) :
    ip (∑ l, c l • w l) B = ∑ l, c l * ip (w l) B := by
  simp only [ip, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun o _ => ?_
  ring

lemma ip_sum_right {r : ℕ} (c : Fin r → ℝ) (w : Fin r → (Qubits n → Qubits n → ℂ))
    (A : Qubits n → Qubits n → ℂ) :
    ip A (∑ l, c l • w l) = ∑ l, c l * ip A (w l) := by
  simp only [ip, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun o _ => ?_
  ring

lemma ip_self_eq_zero {A : Qubits n → Qubits n → ℂ} (h : ip A A = 0) : A = 0 := by
  have hnn : ∀ o ∈ (Finset.univ : Finset (Qubits n × Qubits n × Bool)),
      0 ≤ outCLM o A * outCLM o A := fun o _ => mul_self_nonneg _
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h
  funext a b
  apply Complex.ext
  · have := hall (a, b, false) (Finset.mem_univ _)
    rw [outCLM_apply, mul_self_eq_zero] at this
    simpa [realCoord] using this
  · have := hall (a, b, true) (Finset.mem_univ _)
    rw [outCLM_apply, mul_self_eq_zero] at this
    simpa [realCoord] using this

/-- The Gram matrix of a family of matrices. -/
noncomputable def gram {r : ℕ} (w : Fin r → (Qubits n → Qubits n → ℂ)) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun l l' => ip (w l) (w l')

lemma gram_det_ne_zero {r : ℕ} (w : Fin r → (Qubits n → Qubits n → ℂ))
    (hw : LinearIndependent ℝ w) : (gram w).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 : ∀ l, ip (w l) (∑ l', c l' • w l') = 0 := by
    intro l
    rw [ip_sum_right]
    have := congrFun hc l
    simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun l' _ => by ring
  have h2 : ip (∑ l, c l • w l) (∑ l, c l • w l) = 0 := by
    rw [ip_sum_left]
    simp [h1]
  have h3 := ip_self_eq_zero h2
  exact hc0 (funext (Fintype.linearIndependent_iff.1 hw c h3))

lemma gram_det_eq_zero {r : ℕ} (w : Fin r → (Qubits n → Qubits n → ℂ))
    (hw : ¬ LinearIndependent ℝ w) : (gram w).det = 0 := by
  obtain ⟨c, hc, l₀, hl₀⟩ := Fintype.not_linearIndependent_iff.1 hw
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨c, fun h => hl₀ (congrFun h l₀), ?_⟩
  funext l
  simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, Pi.zero_apply]
  have h := ip_sum_right c w (w l)
  rw [hc] at h
  have h0 : ip (w l) 0 = 0 := by simp [ip]
  rw [h0] at h
  rw [show (∑ x, ip (w l) (w x) * c x) = ∑ x, c x * ip (w l) (w x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _]
  exact h.symm

end Gram

/-! ### Part (a): the critical set is null -/

lemma tangent_prop {m : ℕ} (x : Config m) (v : Fin m → Fin 4 → Fin 4 → ℂ)
    (hv : v ∈ tangentSpace x) (t : Fin m) :
    ((x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * Matrix.of (v t))ᴴ =
        -((x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * Matrix.of (v t)) ∧
      ((x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * Matrix.of (v t)).trace = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact hv t
  | zero =>
    have e : Matrix.of ((0 : Fin m → Fin 4 → Fin 4 → ℂ) t) = 0 := rfl
    rw [e]; simp
  | add v w _ _ hv hw =>
    have e : Matrix.of ((v + w) t) = Matrix.of (v t) + Matrix.of (w t) := rfl
    rw [e, Matrix.mul_add, Matrix.conjTranspose_add, Matrix.trace_add, hv.1, hw.1, hv.2, hw.2]
    constructor
    · abel
    · simp
  | smul c v _ hv =>
    have e : Matrix.of ((c • v) t) = c • Matrix.of (v t) := rfl
    rw [e, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.trace_smul, hv.1, hv.2]
    constructor
    · simp
    · simp

lemma critical_null {n : ℕ} (B : Architecture n) (k : ℕ) :
    haarProd (k * B.size) (criticalSet B k) = 0 := by
  classical
  have hbdd : BddAbove (Set.range (rankDF B k)) :=
    ⟨Module.finrank ℝ (Qubits n → Qubits n → ℂ), by
      rintro _ ⟨x, rfl⟩
      exact Submodule.finrank_le _⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, rankDF B k x₀ = maxRankDF B k :=
    Nat.sSup_mem (Set.range_nonempty _) hbdd
  set r := maxRankDF B k with hr
  set D : Config (k * B.size) →
      ((Fin (k * B.size) → Fin 4 → Fin 4 → ℂ) →L[ℝ] (Qubits n → Qubits n → ℂ)) :=
    fun x => fderiv ℝ (constructFlat B k) (configFlat x) with hD
  set W : Config (k * B.size) → Submodule ℝ (Qubits n → Qubits n → ℂ) :=
    fun x => (tangentSpace x).map (D x).toLinearMap with hW
  have hWrank : ∀ x, Module.finrank ℝ (W x) = rankDF B k x := fun x => rfl
  have hx₀' : Module.finrank ℝ (W x₀) = r := hx₀
  let bas := Module.finBasisOfFinrankEq ℝ (W x₀) hx₀'
  have hpre : ∀ l, ∃ v ∈ tangentSpace x₀, (D x₀) v = (bas l : Qubits n → Qubits n → ℂ) := by
    intro l
    have := (bas l).2
    simpa using (Submodule.mem_map.1 this)
  choose v hvT hvb using hpre
  have hunit : ∀ (x : Config (k * B.size)) t,
      (x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * (x t : Matrix (Fin 4) (Fin 4) ℂ) = 1 ∧
      (x t : Matrix (Fin 4) (Fin 4) ℂ) * (x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ = 1 := by
    intro x t
    have h := (x t).2.1
    exact ⟨Matrix.mem_unitaryGroup_iff'.1 h, Matrix.mem_unitaryGroup_iff.1 h⟩
  let A : Fin r → Fin (k * B.size) → Matrix (Fin 4) (Fin 4) ℂ :=
    fun l t => (x₀ t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * Matrix.of (v l t)
  let vf : Fin r → Config (k * B.size) → (Fin (k * B.size) → Fin 4 → Fin 4 → ℂ) :=
    fun l x t => ((x t : Matrix (Fin 4) (Fin 4) ℂ) * A l t : Matrix (Fin 4) (Fin 4) ℂ)
  have hA : ∀ l t, (A l t)ᴴ = -(A l t) ∧ (A l t).trace = 0 :=
    fun l t => tangent_prop x₀ (v l) (hvT l) t
  have hvf_mem : ∀ l x, vf l x ∈ tangentSpace x := by
    intro l x
    apply Submodule.subset_span
    intro t
    have e : (x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * Matrix.of (vf l x t) = A l t := by
      show (x t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * ((x t : Matrix (Fin 4) (Fin 4) ℂ) * A l t) = A l t
      rw [← Matrix.mul_assoc, (hunit x t).1, Matrix.one_mul]
    rw [e]
    exact hA l t
  have hvf_x0 : ∀ l, vf l x₀ = v l := by
    intro l
    funext t
    show ((x₀ t : Matrix (Fin 4) (Fin 4) ℂ) *
      ((x₀ t : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * Matrix.of (v l t)) : Matrix (Fin 4) (Fin 4) ℂ) = v l t
    rw [← Matrix.mul_assoc, (hunit x₀ t).2, Matrix.one_mul]
    rfl
  let w : Fin r → Config (k * B.size) → (Qubits n → Qubits n → ℂ) := fun l x => D x (vf l x)
  have hw_mem : ∀ l x, w l x ∈ W x := fun l x => Submodule.mem_map_of_mem (hvf_mem l x)
  have hw_x0 : ∀ l, w l x₀ = bas l := by
    intro l
    show D x₀ (vf l x₀) = bas l
    rw [hvf_x0]
    exact hvb l
  have hli0 : LinearIndependent ℝ (fun l => w l x₀) := by
    have := bas.linearIndependent.map' (W x₀).subtype (Submodule.ker_subtype _)
    have e : (fun l => w l x₀) = (W x₀).subtype ∘ bas := by
      funext l
      simp [hw_x0]
    rw [e]
    exact this
  have hdep : ∀ x ∈ criticalSet B k, ¬ LinearIndependent ℝ (fun l => w l x) := by
    intro x hx hli
    let w' : Fin r → W x := fun l => ⟨w l x, hw_mem l x⟩
    have hli' : LinearIndependent ℝ w' := LinearIndependent.of_comp (W x).subtype hli
    have h1 := hli'.fintype_card_le_finrank
    simp only [Fintype.card_fin] at h1
    have h2 : rankDF B k x < r := hx
    have h3 := hWrank x
    omega
  obtain ⟨P, hP⟩ := isPolyMat_flat B k
  have hwpoly : ∀ l o, IsPolyR (fun x => realCoord (n := n) (w l x) o) := by
    intro l o
    have e : (fun x => realCoord (n := n) (w l x) o) = fun x => ∑ c,
        MvPolynomial.eval (configCoord x) (MvPolynomial.pderiv c (P o)) * flatCoord (vf l x) c := by
      funext x
      show realCoord (n := n) (fderiv ℝ (constructFlat B k) (configFlat x) (vf l x)) o = _
      rw [realCoord_fderiv B k P hP, flatCoord_configFlat]
    rw [e]
    apply IsPolyR.sum
    intro c
    apply IsPolyR.mul (IsPolyR.evalPoly _)
    obtain ⟨t, a, b, s⟩ := c
    have hC : IsPolyC (fun x : Config (k * B.size) =>
        ((x t : Matrix (Fin 4) (Fin 4) ℂ) * A l t) a b) := by
      have e2 : (fun x : Config (k * B.size) => ((x t : Matrix (Fin 4) (Fin 4) ℂ) * A l t) a b) =
          fun x => ∑ d, (x t : Matrix (Fin 4) (Fin 4) ℂ) a d * A l t d b := by
        funext x; simp [Matrix.mul_apply]
      rw [e2]
      apply IsPolyC.sum
      intro d
      exact (IsPolyC.entry t a d).mul (IsPolyC.const _)
    cases s
    · simpa [flatCoord, vf] using hC.1
    · simpa [flatCoord, vf] using hC.2
  have hgram : ∀ l l', IsPolyR (fun x => ip (w l x) (w l' x)) := by
    intro l l'
    simp only [ip, outCLM_apply]
    exact IsPolyR.sum _ _ fun o => (hwpoly l o).mul (hwpoly l' o)
  choose Gp hGp using hgram
  have hq : ∀ x, MvPolynomial.eval (configCoord x) (Matrix.of Gp).det =
      (gram (fun l => w l x)).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    ext l l'
    simp [gram, hGp]
  have hq0 : MvPolynomial.eval (configCoord x₀) (Matrix.of Gp).det ≠ 0 := by
    rw [hq]
    exact gram_det_ne_zero _ hli0
  have hnull := sec2_zero_set_null (k * B.size) (Matrix.of Gp).det ⟨x₀, hq0⟩
  apply measure_mono_null _ hnull
  intro x hx
  simp only [Set.mem_ofPred_eq]
  rw [hq]
  exact gram_det_eq_zero _ (hdep x hx)

end E11

open E11 in
/-- Eq. (11) (arXiv:2205.05668v1, p. 2). Decompose `SU(4)^{k|B|} = R ∪ Rᶜ` into the regular points
of `F_k` (maximal rank of `dF_k`) and the critical points. Then (a) `Rᶜ` has Haar measure zero;
(b) `F_k⁻¹(U(s)) ∩ R` has Haar measure zero whenever `d(s) < d^B(k)`; (c) hence `F_k⁻¹(U(s))` has
Haar measure zero whenever `d(s) < d^B(k)`. -/
theorem solution {n : ℕ} (B : Architecture n) (k : ℕ) :
    haarProd (k * B.size) (criticalSet B k) = 0 ∧
    (∀ s : ℕ, dimU n s < dimB B k →
      haarProd (k * B.size) (F B k ⁻¹' U n s ∩ regularSet B k) = 0) ∧
    (∀ s : ℕ, dimU n s < dimB B k → haarProd (k * B.size) (F B k ⁻¹' U n s) = 0) :=
  ⟨E11.critical_null B k,
   fun s hs => measure_mono_null Set.inter_subset_left (E11.partC B k s hs),
   fun s hs => E11.partC B k s hs⟩
