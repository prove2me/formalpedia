-- Prove2me | solution 1 for GaussEITomo.euler_passive_scheme
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:06:07.227922+00:00
-- url     : https://prove2.me/submissions/aa2b9ff3-79d0-4887-a312-66605300ce8f

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling
import Definitions.hex_4a.hex_90.Def_AgnGaussTomo_vacuum
import Theorems.hex_da.hex_9f.Thm_BosonicLearn_husimi_fourier

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature
  oscillatorTensor oscillatorCharacteristic oscillatorWeylKernel
  OscillatorCharacteristicSummable OscillatorKernel GaussianAt OscillatorCovariance
  varianceForm meanForm)
open GaussEITomo

namespace W70

lemma summ_norm {A : Type} [Fintype A] (ρ : OscillatorKernel A)
    (hρ : OscillatorCharacteristicSummable ρ) (ξ : InterleavedQuadrature A → ℝ) (u : Occupation A) :
    Summable (fun v => ‖ρ u v * oscillatorWeylKernel ξ v u‖) := by
  have h := (hρ ξ).1 u
  exact summable_norm_iff.mpr h

lemma summ_norm2 {A : Type} [Fintype A] (ρ : OscillatorKernel A)
    (hρ : OscillatorCharacteristicSummable ρ) (ξ : InterleavedQuadrature A → ℝ) :
    Summable (fun u => ‖∑' v, ρ u v * oscillatorWeylKernel ξ v u‖) := by
  have h := (hρ ξ).2
  exact summable_norm_iff.mpr h

/-- The Weyl kernel of `A ⊕ B` modes factorizes. -/
lemma weyl_sum {A B : Type} [Fintype A] [Fintype B] (η : InterleavedQuadrature (A ⊕ B) → ℝ)
    (v u : Occupation (A ⊕ B)) :
    oscillatorWeylKernel η v u =
      oscillatorWeylKernel (fun a : InterleavedQuadrature A => η (Sum.inl a.1, a.2))
          (v ∘ Sum.inl) (u ∘ Sum.inl) *
        oscillatorWeylKernel (fun b : InterleavedQuadrature B => η (Sum.inr b.1, b.2))
          (v ∘ Sum.inr) (u ∘ Sum.inr) := by
  simp only [oscillatorWeylKernel, Fintype.prod_sum_type, Function.comp]

lemma inner_tensor {A B : Type} [Fintype A] [Fintype B] (ρ : OscillatorKernel A)
    (σ : OscillatorKernel B)
    (hρ : OscillatorCharacteristicSummable ρ) (hσ : OscillatorCharacteristicSummable σ)
    (η : InterleavedQuadrature (A ⊕ B) → ℝ) (u : Occupation (A ⊕ B)) :
    ∑' v, oscillatorTensor ρ σ u v * oscillatorWeylKernel η v u =
        (∑' v1, ρ (u ∘ Sum.inl) v1 *
          oscillatorWeylKernel (fun a : InterleavedQuadrature A => η (Sum.inl a.1, a.2))
            v1 (u ∘ Sum.inl)) *
          (∑' v2, σ (u ∘ Sum.inr) v2 *
            oscillatorWeylKernel (fun b : InterleavedQuadrature B => η (Sum.inr b.1, b.2))
              v2 (u ∘ Sum.inr)) := by
  rw [tsum_mul_tsum_of_summable_norm (summ_norm ρ hρ _ _) (summ_norm σ hσ _ _)]
  rw [← (Equiv.sumArrowEquivProdArrow A B ℕ).tsum_eq]
  congr 1
  funext v
  simp only [oscillatorTensor, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk]
  rw [weyl_sum η v u]
  ring

/-- Characteristic function of a tensor product. -/
lemma char_tensor {A B : Type} [Fintype A] [Fintype B] (ρ : OscillatorKernel A)
    (σ : OscillatorKernel B)
    (hρ : OscillatorCharacteristicSummable ρ) (hσ : OscillatorCharacteristicSummable σ)
    (η : InterleavedQuadrature (A ⊕ B) → ℝ) :
    oscillatorCharacteristic (oscillatorTensor ρ σ) η =
      oscillatorCharacteristic ρ (fun a => η (Sum.inl a.1, a.2)) *
        oscillatorCharacteristic σ (fun b => η (Sum.inr b.1, b.2)) := by
  unfold oscillatorCharacteristic
  simp_rw [inner_tensor ρ σ hρ hσ η]
  rw [tsum_mul_tsum_of_summable_norm (summ_norm2 ρ hρ _) (summ_norm2 σ hσ _)]
  rw [← (Equiv.sumArrowEquivProdArrow A B ℕ).tsum_eq]
  rfl

/-! ### Beam splitter acting on the homodyne vector -/

lemma bs_ll {n : ℕ} (i j : Fin n) (a b : Fin 2) :
    beamSplitter n (Sum.inl i, a) (Sum.inl j, b) = if a = b ∧ i = j then 1 / Real.sqrt 2 else 0 := by
  unfold beamSplitter
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma bs_lr {n : ℕ} (i j : Fin n) (a b : Fin 2) :
    beamSplitter n (Sum.inl i, a) (Sum.inr j, b) = if a = b ∧ i = j then 1 / Real.sqrt 2 else 0 := by
  unfold beamSplitter
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma bs_rl {n : ℕ} (i j : Fin n) (a b : Fin 2) :
    beamSplitter n (Sum.inr i, a) (Sum.inl j, b) = if a = b ∧ i = j then 1 / Real.sqrt 2 else 0 := by
  unfold beamSplitter
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma bs_rr {n : ℕ} (i j : Fin n) (a b : Fin 2) :
    beamSplitter n (Sum.inr i, a) (Sum.inr j, b) = if a = b ∧ i = j then -1 / Real.sqrt 2 else 0 := by
  unfold beamSplitter
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma embed_l {n : ℕ} (ζ : InterleavedQuadrature (Fin n) → ℝ) (x : Fin n) (y : Fin 2) :
    embedXP ζ (Sum.inl x, y) = if y = 0 then ζ (x, 0) else 0 := rfl

lemma embed_r {n : ℕ} (ζ : InterleavedQuadrature (Fin n) → ℝ) (x : Fin n) (y : Fin 2) :
    embedXP ζ (Sum.inr x, y) = if y = 1 then ζ (x, 1) else 0 := rfl

lemma bs_inl {n : ℕ} (ζ : InterleavedQuadrature (Fin n) → ℝ) (i : Fin n) (c : Fin 2) :
    ((beamSplitter n).transpose.mulVec (embedXP ζ)) (Sum.inl i, c) = ζ (i, c) / Real.sqrt 2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, bs_ll, bs_rl, embed_l, embed_r]
  fin_cases c <;> simp [ite_and, Finset.sum_ite_eq'] <;> ring

lemma bs_inr {n : ℕ} (ζ : InterleavedQuadrature (Fin n) → ℝ) (i : Fin n) (c : Fin 2) :
    ((beamSplitter n).transpose.mulVec (embedXP ζ)) (Sum.inr i, c) =
      (if c = 0 then ζ (i, 0) else -ζ (i, 1)) / Real.sqrt 2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, bs_lr, bs_rr, embed_l, embed_r]
  fin_cases c <;> simp [ite_and, Finset.sum_ite_eq'] <;> ring

/-- The sign vector of `zflip`. -/
lemma zflip_mulVec {n : ℕ} (x : InterleavedQuadrature (Fin n) → ℝ) (a : InterleavedQuadrature (Fin n)) :
    ((zflip (Fin n)).mulVec x) a = (if a.2 = 0 then 1 else -1) * x a := by
  simp [zflip, Matrix.mulVec_diagonal]

/-! ### Characteristic functions of measures on `ι → ℝ` -/

lemma cont_char {ι : Type} [Fintype ι] (x : ι → ℝ) :
    Continuous (fun y : ι → ℝ => Complex.exp (Complex.I * ((∑ a, x a * y a : ℝ) : ℂ))) := by
  fun_prop

/-- Characteristic function of a measure on `ι → ℝ`. -/
noncomputable def pcf {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) (x : ι → ℝ) : ℂ :=
  ∫ y, Complex.exp (Complex.I * ((∑ a, x a * y a : ℝ) : ℂ)) ∂ν

/-- The scaled homodyne outcome of the beam-splitter scheme has characteristic function
`χ_{ρ₁}(x) χ_{ρ₂}(Zx)`. -/
lemma homodyne_core {n : ℕ} (ρ₁ ρ₂ : OscillatorKernel (Fin n))
    (hs₁ : OscillatorCharacteristicSummable ρ₁) (hs₂ : OscillatorCharacteristicSummable ρ₂)
    (τ : OscillatorKernel (Fin n ⊕ Fin n))
    (hτ : IsGaussianUnitaryImage (beamSplitter n) (oscillatorTensor ρ₁ ρ₂) τ)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ μ)
    (x : InterleavedQuadrature (Fin n) → ℝ) :
    pcf (μ.map (fun y => Real.sqrt 2 • y)) x =
      oscillatorCharacteristic ρ₁ x * oscillatorCharacteristic ρ₂ ((zflip (Fin n)).mulVec x) := by
  unfold pcf
  rw [integral_map (by fun_prop) (cont_char x).aestronglyMeasurable]
  have h1 : ∀ y : InterleavedQuadrature (Fin n) → ℝ,
      (∑ a, x a * (Real.sqrt 2 • y) a) = ∑ a, (Real.sqrt 2 • x) a * y a := by
    intro y
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h1]
  rw [hμ.2, hτ, char_tensor _ _ hs₁ hs₂]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  congr 1
  · congr 1
    funext a
    rw [bs_inl]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  · congr 1
    funext a
    rw [bs_inr, zflip_mulVec]
    obtain ⟨i, c⟩ := a
    fin_cases c <;> simp [Pi.smul_apply, smul_eq_mul] <;> field_simp

lemma pcf_map_toLp {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) (t : EuclideanSpace ℝ ι) :
    charFun (ν.map (WithLp.toLp 2)) t = pcf ν (WithLp.ofLp t) := by
  have hc : Continuous fun x : EuclideanSpace ℝ ι => Complex.exp ((inner ℝ x t : ℝ) * Complex.I) := by
    fun_prop
  rw [charFun_apply, integral_map (by fun_prop) hc.aestronglyMeasurable]
  unfold pcf
  congr 1
  funext y
  congr 1
  simp [PiLp.inner_apply, mul_comm]

lemma pcf_ext {ι : Type} [Fintype ι] (ν₁ ν₂ : Measure (ι → ℝ)) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (h : ∀ x, pcf ν₁ x = pcf ν₂ x) : ν₁ = ν₂ := by
  have key : ν₁.map (WithLp.toLp 2) = ν₂.map (WithLp.toLp 2) := by
    apply Measure.ext_of_charFun
    funext t
    rw [pcf_map_toLp, pcf_map_toLp, h]
  have e : ∀ ν : Measure (ι → ℝ), (ν.map (WithLp.toLp 2)).map WithLp.ofLp = ν := by
    intro ν
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have : (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → (ι → ℝ)) = id := by
      funext y
      rfl
    rw [this, Measure.map_id]
  rw [← e ν₁, ← e ν₂, key]

lemma pcf_gaussLaw {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ℝ) (C : Matrix ι ι ℝ)
    (hC : C.PosSemidef) (x : ι → ℝ) :
    pcf (gaussLaw M C) x = Complex.exp (Complex.I * ((∑ a, x a * M a : ℝ) : ℂ) -
      ((∑ a, ∑ b, x a * C a b * x b : ℝ) : ℂ) / 2) := by
  unfold pcf gaussLaw
  rw [integral_map (by fun_prop) (cont_char x).aestronglyMeasurable]
  have := ProbabilityTheory.charFun_multivariateGaussian (μ := WithLp.toLp 2 M) hC (WithLp.toLp 2 x)
  rw [charFun_apply] at this
  convert this using 2
  · funext z
    congr 1
    simp [PiLp.inner_apply, mul_comm]
  · simp [PiLp.inner_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm,
      mul_assoc]

lemma norm_pcf_le {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (x : ι → ℝ) : ‖pcf ν x‖ ≤ 1 := by
  unfold pcf
  have h : ∀ᵐ y ∂ν, ‖Complex.exp (Complex.I * ((∑ a, x a * y a : ℝ) : ℂ))‖ ≤ 1 := by
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Complex.norm_exp]
    simp
  calc ‖∫ y, Complex.exp (Complex.I * ((∑ a, x a * y a : ℝ) : ℂ)) ∂ν‖ ≤ 1 * ν.real Set.univ :=
        norm_integral_le_of_norm_le_const h
    _ = 1 := by simp

lemma psd_of_pcf {ι : Type} [Fintype ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (M : ι → ℝ) (C : Matrix ι ι ℝ) (hCs : C.transpose = C)
    (h : ∀ x, pcf ν x = Complex.exp (Complex.I * ((∑ a, x a * M a : ℝ) : ℂ) -
      ((∑ a, ∑ b, x a * C a b * x b : ℝ) : ℂ) / 2)) : C.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · show Matrix.conjTranspose C = C
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hCs
  · intro x
    have hle := norm_pcf_le ν x
    rw [h x, Complex.norm_exp] at hle
    have hre : (Complex.I * ((∑ a, x a * M a : ℝ) : ℂ) -
        ((∑ a, ∑ b, x a * C a b * x b : ℝ) : ℂ) / 2).re = -(∑ a, ∑ b, x a * C a b * x b) / 2 := by
      simp [Complex.sub_re, Complex.mul_re, Complex.div_re]
      ring
    rw [hre, Real.exp_le_one_iff] at hle
    have h0 : 0 ≤ ∑ a, ∑ b, x a * C a b * x b := by linarith
    have e : dotProduct (star x) (C.mulVec x) = ∑ a, ∑ b, x a * C a b * x b := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    rw [e]
    exact h0

lemma zflip_conj {n : ℕ} (V : OscillatorCovariance (Fin n)) (a b : InterleavedQuadrature (Fin n)) :
    (zflip (Fin n) * V * zflip (Fin n)) a b =
      (if a.2 = 0 then 1 else -1) * V a b * (if b.2 = 0 then 1 else -1) := by
  simp [zflip, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Lemma 5, from the characteristic functions of the two input states. -/
theorem lemma5_main {n : ℕ} (ρ₁ ρ₂ : OscillatorKernel (Fin n))
    (m₁ m₂ : InterleavedQuadrature (Fin n) → ℝ) (V₁ V₂ : OscillatorCovariance (Fin n))
    (hs₁ : OscillatorCharacteristicSummable ρ₁) (hs₂ : OscillatorCharacteristicSummable ρ₂)
    (hV₁ : V₁.transpose = V₁) (hV₂ : V₂.transpose = V₂)
    (hc₁ : ∀ ξ, oscillatorCharacteristic ρ₁ ξ =
      Complex.exp (((-varianceForm V₁ ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm m₁ ξ : ℂ)))
    (hc₂ : ∀ ξ, oscillatorCharacteristic ρ₂ ξ =
      Complex.exp (((-varianceForm V₂ ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm m₂ ξ : ℂ)))
    (τ : OscillatorKernel (Fin n ⊕ Fin n))
    (hτ : IsGaussianUnitaryImage (beamSplitter n) (oscillatorTensor ρ₁ ρ₂) τ)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ μ) :
    μ.map (fun y => Real.sqrt 2 • y) =
      gaussLaw (m₁ + (zflip (Fin n)).mulVec m₂)
        ((1 / 2 : ℝ) • (V₁ + zflip (Fin n) * V₂ * zflip (Fin n))) := by
  set C : OscillatorCovariance (Fin n) := (1 / 2 : ℝ) • (V₁ + zflip (Fin n) * V₂ * zflip (Fin n))
    with hCdef
  set M : InterleavedQuadrature (Fin n) → ℝ := m₁ + (zflip (Fin n)).mulVec m₂ with hMdef
  have : IsProbabilityMeasure μ := hμ.1
  have hprob : IsProbabilityMeasure (μ.map (fun y => Real.sqrt 2 • y)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hCe : ∀ a b, C a b = (1 / 2) * (V₁ a b +
      (if a.2 = 0 then 1 else -1) * V₂ a b * (if b.2 = 0 then 1 else -1)) := by
    intro a b
    rw [hCdef, Matrix.smul_apply, Matrix.add_apply, zflip_conj, smul_eq_mul]
  have hform : ∀ x, pcf (μ.map (fun y => Real.sqrt 2 • y)) x =
      Complex.exp (Complex.I * ((∑ a, x a * M a : ℝ) : ℂ) -
        ((∑ a, ∑ b, x a * C a b * x b : ℝ) : ℂ) / 2) := by
    intro x
    rw [homodyne_core ρ₁ ρ₂ hs₁ hs₂ τ hτ μ hμ x, hc₁, hc₂, ← Complex.exp_add]
    have e1 : (∑ a, x a * M a) = meanForm m₁ x + meanForm m₂ ((zflip (Fin n)).mulVec x) := by
      simp only [hMdef, meanForm, Pi.add_apply, zflip_mulVec, mul_add, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring
    have e2 : (∑ a, ∑ b, x a * C a b * x b) =
        (varianceForm V₁ x + varianceForm V₂ ((zflip (Fin n)).mulVec x)) / 2 := by
      simp only [hCe, varianceForm, zflip_mulVec, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    rw [e1, e2]
    congr 1
    push_cast
    ring
  have hCs : C.transpose = C := by
    ext a b
    have h1 := congrFun (congrFun hV₁ a) b
    have h2 := congrFun (congrFun hV₂ a) b
    simp only [Matrix.transpose_apply] at h1 h2
    rw [Matrix.transpose_apply, hCe, hCe, h1, h2]
    ring
  have hC := psd_of_pcf _ M C hCs hform
  have : IsFiniteMeasure (gaussLaw M C) := by
    unfold gaussLaw
    infer_instance
  apply pcf_ext
  intro x
  rw [hform, pcf_gaussLaw M C hC]

/-! ### Transpose of a state -/

lemma disp_conj (z : ℂ) (m k : ℕ) :
    star (QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix z m k) =
      QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix (star z) m k := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.normSq_conj]
  congr 1
  simp only [map_sum, map_div₀, map_mul, map_pow, map_neg, Complex.conj_conj, map_natCast]

/-- `ξ ↦ (−ξ_x, ξ_p)`. -/
def refl {I : Type} (ξ : InterleavedQuadrature I → ℝ) : InterleavedQuadrature I → ℝ :=
  fun a => if a.2 = 0 then -ξ a else ξ a

lemma weyl_conj {I : Type} [Fintype I] (ξ : InterleavedQuadrature I → ℝ) (v u : Occupation I) :
    star (oscillatorWeylKernel ξ v u) = oscillatorWeylKernel (refl ξ) v u := by
  unfold oscillatorWeylKernel
  rw [star_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [disp_conj]
  congr 1
  simp only [refl]
  apply Complex.ext <;> simp [Complex.star_def, Complex.div_re, Complex.div_im]

lemma state_herm {I : Type} (ρ : State I) (u v : I) :
    ρ.coefficients v u = star (ρ.coefficients u v) := by
  classical
  have hX := ρ.density.2.1
  by_cases huv : u = v
  · subst huv
    have h := (hX {u} (fun _ => 1)).1
    simp at h
    apply Complex.ext <;> simp [h]
  · have h1 := (hX {u, v} (fun i => if i = u then 1 else if i = v then 1 else 0)).1
    have h2 := (hX {u, v} (fun i => if i = u then 1 else if i = v then Complex.I else 0)).1
    have h3 := (hX {u} (fun _ => 1)).1
    have h4 := (hX {v} (fun _ => 1)).1
    simp [Finset.sum_pair huv, huv, Ne.symm huv] at h1 h2 h3 h4
    apply Complex.ext <;> simp <;> linarith

lemma transpose_term {I : Type} [Fintype I] (ρ : State (Occupation I))
    (ξ : InterleavedQuadrature I → ℝ) (u v : Occupation I) :
    fockTranspose ρ.coefficients u v * oscillatorWeylKernel ξ v u =
      star (ρ.coefficients u v * oscillatorWeylKernel (refl ξ) v u) := by
  have hr : refl (refl ξ) = ξ := by
    funext a
    simp only [refl]
    split_ifs <;> ring
  rw [star_mul', weyl_conj, hr, fockTranspose, state_herm ρ u v]

lemma summ_transpose {I : Type} [Fintype I] (ρ : State (Occupation I))
    (hs : OscillatorCharacteristicSummable ρ.coefficients) :
    OscillatorCharacteristicSummable (fockTranspose ρ.coefficients) := by
  intro ξ
  have h := hs (refl ξ)
  constructor
  · intro u
    simp_rw [transpose_term ρ ξ u]
    exact (h.1 u).star
  · simp_rw [transpose_term ρ ξ, ← tsum_star]
    exact h.2.star

lemma char_transpose {I : Type} [Fintype I] (ρ : State (Occupation I))
    (ξ : InterleavedQuadrature I → ℝ) :
    oscillatorCharacteristic (fockTranspose ρ.coefficients) ξ =
      star (oscillatorCharacteristic ρ.coefficients (refl ξ)) := by
  unfold oscillatorCharacteristic
  simp_rw [transpose_term ρ ξ, ← tsum_star]

lemma char_transpose_gauss {n : ℕ} (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hc : ∀ ξ, oscillatorCharacteristic ρ.coefficients ξ =
      Complex.exp (((-varianceForm V ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm m ξ : ℂ)))
    (ξ : InterleavedQuadrature (Fin n) → ℝ) :
    oscillatorCharacteristic (fockTranspose ρ.coefficients) ξ =
      Complex.exp (((-varianceForm (zflip (Fin n) * V * zflip (Fin n)) ξ / 4 : ℝ) : ℂ) +
        Complex.I * (meanForm ((zflip (Fin n)).mulVec m) ξ : ℂ)) := by
  rw [char_transpose, hc]
  have e1 : varianceForm V (refl ξ) = varianceForm (zflip (Fin n) * V * zflip (Fin n)) ξ := by
    simp only [varianceForm, zflip_conj, refl]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    split_ifs <;> ring
  have e2 : meanForm m (refl ξ) = -meanForm ((zflip (Fin n)).mulVec m) ξ := by
    simp only [meanForm, zflip_mulVec, refl, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> ring
  rw [e1, e2, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-! ### The heterodyne law -/

/-- Grouped index of an interleaved quadrature. -/
def gidx {n : ℕ} (a : InterleavedQuadrature (Fin n)) : Fin n ⊕ Fin n :=
  if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1

lemma sum_gidx {n : ℕ} (f : Fin n ⊕ Fin n → ℝ) :
    ∑ a : InterleavedQuadrature (Fin n), f (gidx a) = ∑ b, f b := by
  simp [gidx, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_sum_type,
    Finset.sum_add_distrib]

/-- The grouped copy of an interleaved vector. -/
def grp {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun j => ξ (j, 0)) (fun j => ξ (j, 1))

lemma grp_gidx {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) (a : InterleavedQuadrature (Fin n)) :
    grp ξ (gidx a) = ξ a := by
  obtain ⟨j, c⟩ := a
  fin_cases c <;> rfl

lemma pcf_hetLaw {n : ℕ} (ρ : State (Occupation (Fin n))) (ξ : InterleavedQuadrature (Fin n) → ℝ) :
    pcf (hetLaw ρ.coefficients) ξ =
      ((Real.exp (-(∑ a, ξ a ^ 2) / 4) : ℝ) : ℂ) * oscillatorCharacteristic ρ.coefficients ξ := by
  obtain ⟨_, hQ0, hQm, _, hF⟩ := BosonicLearn.husimi_fourier ρ
  have step1 : pcf (hetLaw ρ.coefficients) ξ =
      ∫ β : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        Complex.exp (Complex.I * ((∑ a, ξ a * WithLp.ofLp β (gidx a) : ℝ) : ℂ))
          ∂(BosonicLearn.heterodyneLaw ρ.coefficients) := by
    unfold pcf hetLaw
    rw [integral_map (by fun_prop) (cont_char ξ).aestronglyMeasurable]
    rfl
  have hfm : Measurable (fun β : EuclideanSpace ℝ (Fin n ⊕ Fin n) =>
      (BosonicLearn.husimiQ ρ.coefficients (WithLp.ofLp β)).toNNReal) :=
    (hQm.comp (WithLp.measurable_ofLp _ _)).real_toNNReal
  have step2 : ∫ β : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        Complex.exp (Complex.I * ((∑ a, ξ a * WithLp.ofLp β (gidx a) : ℝ) : ℂ))
          ∂(BosonicLearn.heterodyneLaw ρ.coefficients) =
      ∫ β : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        (BosonicLearn.husimiQ ρ.coefficients (WithLp.ofLp β)).toNNReal •
          Complex.exp (Complex.I * ((∑ a, ξ a * WithLp.ofLp β (gidx a) : ℝ) : ℂ)) := by
    unfold BosonicLearn.heterodyneLaw
    exact integral_withDensity_eq_integral_smul hfm _
  have step3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin n ⊕ Fin n)).integral_comp' (fun x : Fin n ⊕ Fin n → ℝ =>
      (BosonicLearn.husimiQ ρ.coefficients x).toNNReal •
        Complex.exp (Complex.I * ((∑ a, ξ a * x (gidx a) : ℝ) : ℂ)))
  have step4 : ∀ x : Fin n ⊕ Fin n → ℝ,
      (BosonicLearn.husimiQ ρ.coefficients x).toNNReal •
        Complex.exp (Complex.I * ((∑ a, ξ a * x (gidx a) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((∑ b, grp ξ b * x b : ℝ) : ℂ)) *
        ((BosonicLearn.husimiQ ρ.coefficients x : ℝ) : ℂ) := by
    intro x
    have hs : (∑ a, ξ a * x (gidx a)) = ∑ b, grp ξ b * x b := by
      rw [← sum_gidx (fun b => grp ξ b * x b)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [grp_gidx]
    rw [hs, NNReal.smul_def, Real.coe_toNNReal _ (hQ0 x), Complex.real_smul, mul_comm]
  have hint : (fun a : InterleavedQuadrature (Fin n) =>
      if a.2 = 0 then grp ξ (Sum.inl a.1) else grp ξ (Sum.inr a.1)) = ξ := by
    funext a
    obtain ⟨j, c⟩ := a
    fin_cases c <;> rfl
  have hsq : (∑ b, grp ξ b ^ 2) = ∑ a, ξ a ^ 2 := by
    rw [← sum_gidx (fun b => grp ξ b ^ 2)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [grp_gidx]
  rw [step1, step2]
  simp only [MeasurableEquiv.coe_toLp_symm] at step3
  rw [step3]
  simp_rw [step4]
  rw [hF (grp ξ), hint, hsq]

lemma hetLaw_finite {n : ℕ} (ρ : State (Occupation (Fin n))) :
    IsFiniteMeasure (hetLaw ρ.coefficients) := by
  obtain ⟨_, _, _, hQi, _⟩ := BosonicLearn.husimi_fourier ρ
  have hi : Integrable (fun β : EuclideanSpace ℝ (Fin n ⊕ Fin n) =>
      BosonicLearn.husimiQ ρ.coefficients (WithLp.ofLp β)) := by
    have := (PiLp.volume_preserving_ofLp (Fin n ⊕ Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n ⊕ Fin n → ℝ)).symm.measurableEmbedding
      (g := BosonicLearn.husimiQ ρ.coefficients)
    exact this.mpr hQi
  have : IsFiniteMeasure (BosonicLearn.heterodyneLaw ρ.coefficients) := by
    unfold BosonicLearn.heterodyneLaw
    exact isFiniteMeasure_withDensity_ofReal hi.2
  unfold hetLaw
  infer_instance

/-! ### Linear images -/

lemma sum_mulVec {ι : Type} [Fintype ι] (S : Matrix ι ι ℝ) (ξ y : ι → ℝ) :
    (∑ a, ξ a * S.mulVec y a) = ∑ b, S.transpose.mulVec ξ b * y b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma pcf_map_mulVec {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) (S : Matrix ι ι ℝ)
    (ξ : ι → ℝ) : pcf (ν.map (fun y => S.mulVec y)) ξ = pcf ν (S.transpose.mulVec ξ) := by
  unfold pcf
  rw [integral_map (Continuous.measurable (by fun_prop)).aemeasurable
    (cont_char ξ).aestronglyMeasurable]
  simp_rw [sum_mulVec]

lemma pcf_map_comp {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) (f : (ι → ℝ) → (ι → ℝ))
    (hf : Measurable f) (S : Matrix ι ι ℝ) (ξ : ι → ℝ) :
    pcf (ν.map (fun y => S.mulVec (f y))) ξ = pcf (ν.map f) (S.transpose.mulVec ξ) := by
  have hS : Measurable (fun y : ι → ℝ => S.mulVec y) := Continuous.measurable (by fun_prop)
  rw [show (fun y => S.mulVec (f y)) = (fun y => S.mulVec y) ∘ f from rfl,
    ← Measure.map_map hS hf, pcf_map_mulVec]

lemma vf_eq {I : Type} [Fintype I] (M : OscillatorCovariance I) (v : InterleavedQuadrature I → ℝ) :
    varianceForm M v = dotProduct v (M.mulVec v) := by
  simp only [varianceForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma quad_conj {ι : Type} [Fintype ι] (A M : Matrix ι ι ℝ) (ξ : ι → ℝ) :
    dotProduct (A.mulVec ξ) (M.mulVec (A.mulVec ξ)) =
      dotProduct ξ ((A.transpose * M * A).mulVec ξ) := by
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-! ### Symplectic matrices are invertible -/

lemma omega_sq (n : ℕ) : Omega (Fin n) * Omega (Fin n) = -1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Omega,
    Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp
  · fin_cases a <;> fin_cases b <;> simp [hij, eq_comm]

lemma symp_mul_inv {n : ℕ} (S : OscillatorCovariance (Fin n)) (hS : IsSymplectic S) :
    S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 := by
  have h1 : S * (-(Omega (Fin n) * S.transpose * Omega (Fin n))) = 1 := by
    have : S * (Omega (Fin n) * S.transpose * Omega (Fin n)) = -1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have := hS
      unfold IsSymplectic at this
      rw [this, omega_sq]
    rw [Matrix.mul_neg, this, neg_neg]
  have hinv := Matrix.inv_eq_right_inv h1
  rw [hinv]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

lemma zflip_sq (n : ℕ) : zflip (Fin n) * zflip (Fin n) = 1 := by
  rw [zflip, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  split_ifs <;> norm_num

lemma zflip_t (n : ℕ) : (zflip (Fin n)).transpose = zflip (Fin n) := Matrix.diagonal_transpose _

/-- Proposition 15, for an arbitrary input state. -/
theorem prop15_main {n : ℕ} (ρ : State (Occupation (Fin n))) (S : OscillatorCovariance (Fin n))
    (hS : IsSymplectic S) (σ : State (Occupation (Fin n)))
    (hσ : ∀ ξ, oscillatorCharacteristic σ.coefficients ξ = Complex.exp
      (((-varianceForm (zflip (Fin n) * S⁻¹ * S⁻¹.transpose * zflip (Fin n)) ξ / 4 : ℝ) : ℂ) +
        Complex.I * (meanForm (0 : InterleavedQuadrature (Fin n) → ℝ) ξ : ℂ)))
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ.coefficients σ.coefficients) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ)
    (τS : State (Occupation (Fin n)))
    (hτS : IsGaussianUnitaryImage S ρ.coefficients τS.coefficients) :
    μ.map (fun y => S.mulVec (Real.sqrt 2 • y)) = hetLaw τS.coefficients := by
  have hsρ := (BosonicLearn.husimi_fourier ρ).1
  have hsσ := (BosonicLearn.husimi_fourier σ).1
  have : IsProbabilityMeasure μ := hμ.1
  have : IsFiniteMeasure (hetLaw τS.coefficients) := hetLaw_finite τS
  have hinv := symp_mul_inv S hS
  apply pcf_ext
  intro ξ
  rw [pcf_map_comp μ (fun y => Real.sqrt 2 • y) (by fun_prop) S ξ,
    homodyne_core ρ.coefficients σ.coefficients hsρ hsσ τ.coefficients hτ μ hμ, pcf_hetLaw, hτS,
    hσ]
  have hmf : meanForm (0 : InterleavedQuadrature (Fin n) → ℝ)
      ((zflip (Fin n)).mulVec (S.transpose.mulVec ξ)) = 0 := by
    simp [meanForm]
  have hM : (zflip (Fin n) * S.transpose).transpose *
      (zflip (Fin n) * S⁻¹ * S⁻¹.transpose * zflip (Fin n)) * (zflip (Fin n) * S.transpose) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, zflip_t]
    have hzz : ∀ X : OscillatorCovariance (Fin n), zflip (Fin n) * (zflip (Fin n) * X) = X := by
      intro X
      rw [← Matrix.mul_assoc, zflip_sq, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hzz]
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul, ← Matrix.transpose_mul, hinv.1,
      Matrix.transpose_one]
  have hvf : varianceForm (zflip (Fin n) * S⁻¹ * S⁻¹.transpose * zflip (Fin n))
      ((zflip (Fin n)).mulVec (S.transpose.mulVec ξ)) = ∑ a, ξ a ^ 2 := by
    rw [vf_eq, Matrix.mulVec_mulVec, quad_conj, hM, Matrix.one_mulVec]
    simp [dotProduct, sq]
  rw [hmf, hvf, Complex.ofReal_exp]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  ring_nf

/-! ### Vacuum and the Euler scheme -/

lemma normSq_alpha (x p : ℝ) :
    Complex.normSq ((-(p : ℂ) + Complex.I * (x : ℂ)) / (Real.sqrt 2 : ℂ)) = (x ^ 2 + p ^ 2) / 2 := by
  rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  simp [Complex.normSq_apply]
  ring

lemma char_vacuum (n : ℕ) (ξ : InterleavedQuadrature (Fin n) → ℝ) :
    oscillatorCharacteristic (AgnGaussTomo.vacuum n) ξ =
      ((Real.exp (-(∑ a, ξ a ^ 2) / 4) : ℝ) : ℂ) := by
  have h1 : ∀ u : Occupation (Fin n),
      ∑' v, AgnGaussTomo.vacuum n u v * oscillatorWeylKernel ξ v u =
        if u = 0 then oscillatorWeylKernel ξ 0 0 else 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [tsum_eq_single 0]
      · simp [AgnGaussTomo.vacuum]
      · intro b hb
        simp [AgnGaussTomo.vacuum, hb]
    · simp [AgnGaussTomo.vacuum, hu]
  unfold oscillatorCharacteristic
  simp_rw [h1]
  rw [tsum_ite_eq]
  unfold oscillatorWeylKernel
  simp only [QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix, Pi.zero_apply,
    Nat.factorial_zero, Nat.cast_one, mul_one, Real.sqrt_one, min_self, zero_add,
    Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, div_one, normSq_alpha]
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [Fintype.sum_prod_type, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp only [Fin.sum_univ_two]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- The Euler-decomposition passive scheme, for an arbitrary input state. -/
theorem euler_main {n : ℕ} (ρ : State (Occupation (Fin n)))
    (O₁ O₂ : OscillatorCovariance (Fin n)) (hO₁ : IsSymplecticOrthogonal O₁)
    (z : Fin n → ℝ) (hz : ∀ j, 0 < z j)
    (σ : State (Occupation (Fin n)))
    (hσ : IsGaussianUnitaryImage (squeezeDiag z)⁻¹ (AgnGaussTomo.vacuum n) σ.coefficients)
    (ρ' : State (Occupation (Fin n)))
    (hρ' : IsGaussianUnitaryImage O₂ ρ.coefficients ρ'.coefficients)
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ'.coefficients σ.coefficients) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ)
    (τS : State (Occupation (Fin n)))
    (hτS : IsGaussianUnitaryImage (O₁ * squeezeDiag z * O₂) ρ.coefficients τS.coefficients) :
    μ.map (fun y => O₁.mulVec ((squeezeDiag z).mulVec (Real.sqrt 2 • y))) =
      hetLaw τS.coefficients := by
  have hsρ' := (BosonicLearn.husimi_fourier ρ').1
  have hsσ := (BosonicLearn.husimi_fourier σ).1
  have : IsProbabilityMeasure μ := hμ.1
  have : IsFiniteMeasure (hetLaw τS.coefficients) := hetLaw_finite τS
  -- facts about the diagonal squeezing matrix
  have hd : ∀ a : InterleavedQuadrature (Fin n),
      (if a.2 = 0 then z a.1 else (z a.1)⁻¹) ≠ 0 := by
    intro a
    have := hz a.1
    split_ifs
    · exact ne_of_gt this
    · exact inv_ne_zero (ne_of_gt this)
  have hdet : IsUnit (squeezeDiag z).det := by
    unfold squeezeDiag
    rw [Matrix.det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr (fun a _ => hd a))
  have hZt : (squeezeDiag z).transpose = squeezeDiag z := Matrix.diagonal_transpose _
  have hZit : ((squeezeDiag z)⁻¹).transpose = (squeezeDiag z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hZt]
  have hcomm : squeezeDiag z * zflip (Fin n) = zflip (Fin n) * squeezeDiag z := by
    unfold squeezeDiag zflip
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    ring
  have hconj : (squeezeDiag z)⁻¹ * zflip (Fin n) * squeezeDiag z = zflip (Fin n) := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul]
  have hfun : (fun y => O₁.mulVec ((squeezeDiag z).mulVec (Real.sqrt 2 • y))) =
      fun y => (O₁ * squeezeDiag z).mulVec (Real.sqrt 2 • y) := by
    funext y
    rw [Matrix.mulVec_mulVec]
  rw [hfun]
  apply pcf_ext
  intro ξ
  rw [pcf_map_comp μ (fun y => Real.sqrt 2 • y) (by fun_prop) (O₁ * squeezeDiag z) ξ,
    homodyne_core ρ'.coefficients σ.coefficients hsρ' hsσ τ.coefficients hτ μ hμ, pcf_hetLaw, hτS,
    hρ', hσ, char_vacuum]
  have harg : O₂.transpose.mulVec ((O₁ * squeezeDiag z).transpose.mulVec ξ) =
      (O₁ * squeezeDiag z * O₂).transpose.mulVec ξ := by
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul (O₁ * squeezeDiag z) O₂]
  have hM : ((squeezeDiag z)⁻¹).transpose * zflip (Fin n) * (O₁ * squeezeDiag z).transpose =
      zflip (Fin n) * O₁.transpose := by
    rw [hZit, Matrix.transpose_mul, hZt, ← Matrix.mul_assoc, hconj]
  have hMM : (zflip (Fin n) * O₁.transpose).transpose * 1 * (zflip (Fin n) * O₁.transpose) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, zflip_t, Matrix.mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc (zflip (Fin n)), zflip_sq, Matrix.one_mul, hO₁.2]
  have hnorm : (∑ a, ((((squeezeDiag z)⁻¹).transpose.mulVec
      ((zflip (Fin n)).mulVec ((O₁ * squeezeDiag z).transpose.mulVec ξ))) a) ^ 2) =
      ∑ a, ξ a ^ 2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]
    have := quad_conj (zflip (Fin n) * O₁.transpose) 1 ξ
    rw [Matrix.one_mulVec, hMM, Matrix.one_mulVec] at this
    simpa [dotProduct, sq] using this
  rw [harg, hnorm]
  ring



end W70

theorem solution (n : ℕ) (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V)
    (O₁ O₂ : OscillatorCovariance (Fin n)) (hO₁ : IsSymplecticOrthogonal O₁)
    (hO₂ : IsSymplecticOrthogonal O₂) (z : Fin n → ℝ) (hz : ∀ j, 0 < z j)
    (σ : State (Occupation (Fin n)))
    (hσ : IsGaussianUnitaryImage (squeezeDiag z)⁻¹ (AgnGaussTomo.vacuum n) σ.coefficients)
    (ρ' : State (Occupation (Fin n))) (hρ' : IsGaussianUnitaryImage O₂ ρ.coefficients ρ'.coefficients)
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ'.coefficients σ.coefficients) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ)
    (τS : State (Occupation (Fin n)))
    (hτS : IsGaussianUnitaryImage (O₁ * squeezeDiag z * O₂) ρ.coefficients τS.coefficients) :
    μ.map (fun y => O₁.mulVec ((squeezeDiag z).mulVec (Real.sqrt 2 • y))) =
      hetLaw τS.coefficients :=
  W70.euler_main ρ O₁ O₂ hO₁ z hz σ hσ ρ' hρ' τ hτ μ hμ τS hτS
