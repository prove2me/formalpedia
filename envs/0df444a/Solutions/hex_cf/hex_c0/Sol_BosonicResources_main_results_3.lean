-- Prove2me | solution 3 for BosonicResources.main_results
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T18:21:16.845589+00:00
-- url     : https://prove2.me/submissions/25720685-fda5-4a5f-a8f0-015becaa3b04
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b6.hex_c7.Def_BosonicLearn_collectiveSuccess
import Definitions.hex_8d.hex_ea.Def_BosonicLearn_successProb
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_4a.hex_f7.Def_BosonicLearn_IsPassive
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_6a.hex_27.Def_BosonicResources_IsClassical
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Definitions.hex_8d.hex_75.Def_BosonicResources_NonadaptiveGaussianScheme
import Theorems.hex_b1.hex_56.Thm_BosonicResources_theorem_2
import Theorems.hex_18.hex_6a.Thm_BosonicResources_theorem_4
import Theorems.hex_f9.hex_90.Thm_BosonicResources_theorem_7
import Theorems.hex_36.hex_69.Thm_BosonicResources_theorem_S6
import Theorems.hex_d8.hex_bf.Thm_BosonicResources_theorem_S4
import Theorems.hex_ce.hex_b0.Thm_BosonicResources_passive_gauge_invariance
import Theorems.hex_ad.hex_0c.Thm_BosonicResources_wigner_learning_upper
import Theorems.hex_13.hex_79.Thm_BosonicResources_lemma_B3
import Theorems.hex_e5.hex_ad.Thm_BosonicLearn_vacuum_isGaussianState
import Theorems.hex_06.hex_cc.Thm_BosonicResources_weyl_parseval
import Theorems.hex_60.hex_4a.Thm_BosonicResources_gaussian_integrable_posDef
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

/-! ### Lower bounds for arbitrary measurements -/

/-- Enlarging the bound on the covariance matrix: `Σ ⪯ E·1` and `E ≤ E'` give `Σ ⪯ E'·1`. -/
private lemma bound_mono {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (E E' : ℝ) (h : E ≤ E')
    (hS : (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef) :
    (E' • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef := by
  have e : E' • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S =
      (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S) +
        (E' - E) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    rw [sub_smul]
    abel
  rw [e]
  exact hS.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr h))

private theorem arbitraryMeasurementBounds :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
        ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            IsGaussianState ρ 0 S →
            (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
          c * ((n : ℝ) ^ 2 / ε ^ 2) ≤ N) ∧
        ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            IsPure ρ → IsGaussianState ρ 0 S →
            (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
          c * ((n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε))) ≤ N) := by
  obtain ⟨c₁, hc₁, ε₁, hε₁, E₁, n₁, h₁⟩ := theorem_S6
  obtain ⟨c₂, hc₂, ε₂, hε₂, E₂, n₂, h₂⟩ := theorem_S4
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, min (min ε₁ ε₂) 1, lt_min (lt_min hε₁ hε₂) one_pos,
    max E₁ E₂, max (max n₁ n₂) 1, ?_⟩
  intro n hn ε hε hεlt N P
  have hn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hεlt₁ : ε < ε₁ := hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεlt₂ : ε < ε₂ := hεlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε1 : ε < 1 := hεlt.trans_le (min_le_right _ _)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨fun H => ?_, fun H => ?_⟩
  · -- arbitrary measurements: the passive states of Theorem S6 have zero mean
    have hS6 := h₁ n hn₁ ε hε hεlt₁ N P (fun ρ μ S hpas hG hS => by
      have hμ : μ = 0 := (passive_gauge_invariance ρ hpas μ S hG).1
      rw [hμ] at hG
      exact H ρ S hG (bound_mono S E₁ _ (le_max_left _ _) hS))
    have hx : 0 ≤ (n : ℝ) ^ 2 / ε ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hx).trans hS6
  · -- pure states: Theorem S4
    have hS4 := h₂ n hn₂ ε hε hεlt₂ N P (fun ρ S hpure hG hS =>
      H ρ S hpure hG (bound_mono S E₂ _ (le_max_right _ _) hS))
    have hlog : 0 ≤ Real.log ((n : ℝ) / ε) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hε]
      linarith
    have hx : 0 ≤ (n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε)) := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hx).trans hS4

/-! ### Learning a pure Gaussian state from an estimate of its Wigner distribution -/

open MarkovChainCLT (tvDist)
open QAlgorithms.Papers.Independent.Support50.P14
  (GaussianAt CompleteMoments oscillatorCharacteristic varianceForm meanForm)

noncomputable section

private def qidx (n : ℕ) : Fin n × Fin 2 ≃ Fin n ⊕ Fin n where
  toFun a := if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1
  invFun s := Sum.elim (fun j => (j, 0)) (fun j => (j, 1)) s
  left_inv := by
    rintro ⟨j, k⟩
    fin_cases k <;> simp
  right_inv := by
    rintro (j | j) <;> simp

private lemma qidx_apply (n : ℕ) (a : Fin n × Fin 2) :
    qidx n a = if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1 := rfl

/-! ### The characteristic function of a Gaussian state in matrix form -/

/-- The characteristic function of the Gaussian state `ρ(μ, S)` is
`χ(ξ) = exp(−½ ξᵀ S' ξ + i μ'·ξ)`, with `S'`, `μ'` the covariance and the mean in interleaved labels. -/
private lemma gaussian_char {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S)
    (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic ρ.coefficients ξ =
      Complex.exp (((-(1 / 2) * (ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ)) : ℝ) : ℂ) +
        Complex.I * (((μ ∘ qidx n) ⬝ᵥ ξ : ℝ) : ℂ)) := by
  have hv : -varianceForm
      (fun a b : Fin n × Fin 2 => 2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
        (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) ξ / 4 =
      -(1 / 2) * (ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ)) := by
    have hv2 : varianceForm
        (fun a b : Fin n × Fin 2 => 2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
          (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) ξ =
        2 * (ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ)) := by
      simp only [varianceForm, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, qidx_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hv2]
    ring
  have hm : meanForm (fun a : Fin n × Fin 2 => μ (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)) ξ =
      (μ ∘ qidx n) ⬝ᵥ ξ := by
    simp only [meanForm, dotProduct, Function.comp_apply, qidx_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hχ := h.2 ξ
  rw [hv, hm] at hχ
  exact hχ

/-- The covariance matrix of a Gaussian state is symmetric (in interleaved labels). -/
private lemma gaussian_symm {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S) :
    (S.submatrix (qidx n) (qidx n)).IsSymm := by
  have hsym := h.1.2.1
  refine Matrix.IsSymm.ext fun a b => ?_
  have hab : 2 * S (qidx n b) (qidx n a) = 2 * S (qidx n a) (qidx n b) :=
    congrFun (congrFun hsym a) b
  show S (qidx n b) (qidx n a) = S (qidx n a) (qidx n b)
  linarith


/-- `|χ(ξ)|² = exp(−ξᵀ S' ξ)` for a Gaussian state. -/
private lemma gaussian_char_self {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S)
    (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic ρ.coefficients ξ * star (oscillatorCharacteristic ρ.coefficients ξ) =
      ((Real.exp (-(ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ))) : ℝ) : ℂ) := by
  rw [gaussian_char h, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The covariance matrix of a Gaussian state is positive definite: by Parseval `|χ|² = exp(−ξᵀ S' ξ)` is
integrable, and an integrable Gaussian-type function has a positive definite quadratic form. -/
private lemma gaussian_posDef {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S) :
    (S.submatrix (qidx n) (qidx n)).PosDef := by
  refine gaussian_integrable_posDef _ (gaussian_symm h) ?_
  have hint := (weyl_parseval ρ.coefficients ρ.coefficients ρ.density.1 ρ.density.1).2.2.2.2.1
  have hfun : (fun ξ : Fin n × Fin 2 → ℝ =>
      oscillatorCharacteristic ρ.coefficients ξ * star (oscillatorCharacteristic ρ.coefficients ξ)) =
      fun ξ => ((Real.exp (-(ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ))) : ℝ) : ℂ) :=
    funext fun ξ => gaussian_char_self h ξ
  rw [hfun] at hint
  have hre := hint.re
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
  exact hre

/-- Undo the relabelling: positive definiteness in grouped labels. -/
private lemma posDef_of_submatrix {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : (S.submatrix (qidx n) (qidx n)).PosDef) : S.PosDef := by
  have h' := h.submatrix (qidx n).symm.injective
  have e : (S.submatrix (qidx n) (qidx n)).submatrix (qidx n).symm (qidx n).symm = S := by
    ext a b
    simp
  rwa [e] at h'

private lemma br_gaussian_posDef {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S) : S.PosDef :=
  posDef_of_submatrix (gaussian_posDef h)

open MeasureTheory ProbabilityTheory MarkovChainCLT TopologicalSpace
open scoped ENNReal MatrixOrder

private theorem br_pi_gaussian_ac_fin (n : ℕ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) ≪
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty _ Fin.elim0, Measure.pi_of_empty _ Fin.elim0]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).map_eq
    have hq := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0).map_eq
    have h : (Measure.pi fun _ : Fin (n+1) => gaussianReal 0 1).map e ≪
        (Measure.pi fun _ : Fin (n+1) => (volume : Measure ℝ)).map e := by
      rw [hp, hq]
      exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih
    simpa only [MeasurableEquiv.map_symm_map] using h.map e.symm.measurable

private theorem br_stdGaussian_ac (d : Type) [Fintype d] :
    stdGaussian (EuclideanSpace ℝ d) ≪ volume := by
  let e : Fin (Fintype.card d) ≃ d := (Fintype.equivFin d).symm
  have hp := (measurePreserving_piCongrLeft (fun _ : d => gaussianReal 0 1) e).map_eq
  have hq := (measurePreserving_piCongrLeft (fun _ : d => (volume : Measure ℝ)) e).map_eq
  have hac := (br_pi_gaussian_ac_fin (Fintype.card d)).map (MeasurableEquiv.piCongrLeft (fun _ : d => ℝ) e).measurable
  rw [hp, hq] at hac
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp d).map_eq]
  exact hac.map (WithLp.measurable_toLp 2 _)

private theorem br_gaussian_ac {d : Type} [Fintype d] [DecidableEq d]
    (μ : EuclideanSpace ℝ d) (S : Matrix d d ℝ) (hS : S.PosDef) :
    multivariateGaussian μ S ≪ volume := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hdet : (CFC.sqrt S).det ≠ 0 := by
    have h := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg)
    rw [Matrix.det_mul] at h
    intro hzero
    rw [hzero, zero_mul] at h
    exact hS.det_pos.ne' h.symm
  have hd : T.det ≠ 0 := by
    change LinearMap.det (Matrix.toLin (PiLp.basisFun 2 ℝ d) (PiLp.basisFun 2 ℝ d) (CFC.sqrt S)) ≠ 0
    rwa [LinearMap.det_toLin]
  have hlin := Measure.ContinuousLinearMap.quasiMeasurePreserving volume T hd
  have hshift := quasiMeasurePreserving_add_left (G := EuclideanSpace ℝ d) volume μ
  have hmap := hshift.comp hlin
  exact ((br_stdGaussian_ac d).map hmap.measurable).trans hmap.absolutelyContinuous

private noncomputable def br_densityL1 {X : Type*} [MeasurableSpace X] (m ν : Measure X)
    [IsFiniteMeasure ν] : X →₁[m] ℝ :=
  Measure.integrable_toReal_rnDeriv.toL1 (fun x => (ν.rnDeriv m x).toReal)

private theorem br_tv_le_density_dist {X : Type*} [MeasurableSpace X] (m P Q : Measure X)
    [SigmaFinite m] [IsFiniteMeasure P] [IsFiniteMeasure Q] (hP : P ≪ m) (hQ : Q ≪ m) :
    tvDist P Q ≤ dist (br_densityL1 m P) (br_densityL1 m Q) := by
  let f := fun x => (P.rnDeriv m x).toReal
  let g := fun x => (Q.rnDeriv m x).toReal
  have hf : Integrable f m := Measure.integrable_toReal_rnDeriv
  have hg : Integrable g m := Measure.integrable_toReal_rnDeriv
  have hd : dist (br_densityL1 m P) (br_densityL1 m Q) = ∫ x, ‖f x - g x‖ ∂m := by
    change dist (hf.toL1 f) (hg.toL1 g) = _
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    rfl
  rw [hd]
  unfold tvDist
  refine csSup_le ?_ ?_
  · exact ⟨0, ∅, MeasurableSet.empty, by simp⟩
  rintro v ⟨s, _, rfl⟩
  change |P.real s - Q.real s| ≤ _
  rw [← Measure.setIntegral_toReal_rnDeriv hP s, ← Measure.setIntegral_toReal_rnDeriv hQ s]
  change |(∫ x in s, f x ∂m) - (∫ x in s, g x ∂m)| ≤ _
  rw [← integral_sub hf.integrableOn hg.integrableOn, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => norm_nonneg _)) (hf.sub hg).norm

private theorem br_pure_tv_dense {ι d : Type} [Nonempty ι] [Fintype d] [DecidableEq d]
    (μ : ι → EuclideanSpace ℝ d) (S : ι → Matrix d d ℝ) (hS : ∀ i, (S i).PosDef) :
    ∃ seq : ℕ → ι, ∀ (i : ι) (δ : ℝ), 0 < δ → ∃ k,
      tvDist (multivariateGaussian (μ i) (S i))
        (multivariateGaussian (μ (seq k)) (S (seq k))) < δ := by
  classical
  let P (i : ι) := multivariateGaussian (μ i) (S i)
  have hP (i : ι) : P i ≪ volume := by
    exact br_gaussian_ac _ _ (hS i)
  let F (i : ι) := br_densityL1 volume (P i)
  let R := Set.range F
  let _ : Nonempty R := (Set.range_nonempty F).to_subtype
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let _ : SecondCountableTopology (EuclideanSpace ℝ d →₁[volume] ℝ) := inferInstance
  let _ : SecondCountableTopology R := inferInstance
  let q := denseSeq R
  choose seq hseq using fun k => (q k).property
  refine ⟨seq, ?_⟩
  intro i δ hδ
  obtain ⟨k, hk⟩ := (denseRange_denseSeq R).exists_dist_lt (⟨F i, Set.mem_range_self i⟩ : R) hδ
  refine ⟨k, (br_tv_le_density_dist volume _ _ (hP _) (hP _)).trans_lt ?_⟩
  change dist (F i) (F (seq k)) < δ
  rw [hseq k]
  exact hk

open MeasureTheory MarkovChainCLT Set

private lemma value_gap {X : Type*} [MeasurableSpace X]
    (P Q : ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A) :
    |(P : Measure X).real A - (Q : Measure X).real A| ≤ tvDist (P : Measure X) (Q : Measure X) := by
  unfold tvDist
  refine le_csSup ?_ ⟨A,hA,rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  change |(P : Measure X).real s - (Q : Measure X).real s| ≤ 1
  have p0 := measureReal_nonneg (μ := (P : Measure X)) (s := s)
  have p1 : (P : Measure X).real s ≤ 1 := measureReal_le_one
  have q0 := measureReal_nonneg (μ := (Q : Measure X)) (s := s)
  have q1 : (Q : Measure X).real s ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> linarith

private lemma near_witness {X : Type*} [MeasurableSpace X]
    (P Q : ProbabilityMeasure X) (η : ℝ) (hη : 0 < η) :
    ∃ A : Set X, MeasurableSet A ∧
      tvDist (P : Measure X) (Q : Measure X) ≤ |(P : Measure X).real A - (Q : Measure X).real A| + η := by
  by_contra! hc
  have hh : tvDist (P : Measure X) (Q : Measure X) ≤ tvDist (P : Measure X) (Q : Measure X) - η := by
    apply csSup_le
    · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
    · rintro _ ⟨A,hA,rfl⟩
      have h := hc A hA
      change |(P : Measure X).real A - (Q : Measure X).real A| ≤ _
      linarith
  linarith

private lemma real_triangle (a b c : ℝ) : |a-c| ≤ |a-b| + |b-c| := by
  simpa [Real.dist_eq] using dist_triangle a b c

/-- A measurable minimum-distance decoder for any countable family of probability laws.
The decoder uses one almost optimal total-variation witness for every pair of candidates. -/
theorem countable_tv_decoder {X : Type*} [MeasurableSpace X]
    (P : ℕ → ProbabilityMeasure X) (η : ℝ) (hη : 0 < η) :
    ∃ d : ProbabilityMeasure X → ℕ, Measurable d ∧ ∀ (ν t : ProbabilityMeasure X),
      tvDist (ν : Measure X) t ≤ η →
      (∃ i, tvDist (P i : Measure X) t ≤ η) →
      tvDist (P (d ν) : Measure X) t ≤ 6*η := by
  classical
  -- One witness set per pair gives a countable family of measurable evaluations.
  choose A hA hpair using fun i j => near_witness (P i) (P j) η hη
  let val (ν : ProbabilityMeasure X) (j k : ℕ) := (ν : Measure X).real (A j k)
  let good (ν : ProbabilityMeasure X) (i : ℕ) := ∀ j k, |val (P i) j k - val ν j k| ≤ 2*η
  have hval (j k : ℕ) : Measurable (fun ν : ProbabilityMeasure X => val ν j k) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hA j k)).comp measurable_subtype_coe)
  have hgood (i : ℕ) : MeasurableSet {ν | good ν i} := by
    simp only [good, Set.ofPred_forall]
    refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun k => ?_))
    exact measurableSet_le ((measurable_const.sub (hval j k)).abs) measurable_const
  -- If the compatibility test has no solution, the least acceptable index defaults to zero.
  let ok (ν : ProbabilityMeasure X) (i : ℕ) := good ν i ∨ ¬ ∃ j, good ν j
  have hex (ν : ProbabilityMeasure X) : ∃ i, ok ν i := by
    by_cases h : ∃ i, good ν i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr h⟩
  have hok (i : ℕ) : MeasurableSet {ν | ok ν i} := by
    have eq : {ν | ok ν i} = {ν | good ν i} ∪ (⋃ j, {ν | good ν j})ᶜ := by
      ext ν
      simp [ok]
    rw [eq]
    exact (hgood i).union (MeasurableSet.iUnion hgood).compl
  let d (ν : ProbabilityMeasure X) := Nat.find (hex ν)
  refine ⟨d, measurable_find hex hok, ?_⟩
  rintro ν t hν ⟨b,hb⟩
  have hbg : good ν b := by
    intro j k
    have h1 := (value_gap (P b) t (hA j k)).trans hb
    have h2 := (value_gap ν t (hA j k)).trans hν
    change |val (P b) j k - val t j k| ≤ η at h1
    change |val ν j k - val t j k| ≤ η at h2
    rw [abs_sub_comm] at h2
    linarith [real_triangle (val (P b) j k) (val t j k) (val ν j k)]
  have hd : good ν (d ν) := (Nat.find_spec (hex ν)).resolve_right
      (fun h => h ⟨b,hbg⟩)
  -- Both models fit the same observed law on their distinguishing set to within 2η.
  have hbridge : tvDist (P (d ν) : Measure X) (P b : Measure X) ≤ 5*η := by
    have h := hpair (d ν) b
    change tvDist (P (d ν) : Measure X) (P b : Measure X) ≤ |val (P (d ν)) (d ν) b - val (P b) (d ν) b| + η at h
    have h1 := hd (d ν) b
    have h2 := hbg (d ν) b
    rw [abs_sub_comm] at h2
    linarith [real_triangle (val (P (d ν)) (d ν) b) (val ν (d ν) b) (val (P b) (d ν) b)]
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    have h1 := (value_gap (P (d ν)) (P b) hs).trans hbridge
    have h2 := (value_gap (P b) t hs).trans hb
    change |(P (d ν) : Measure X).real s - (t : Measure X).real s| ≤ _
    linarith [real_triangle ((P (d ν) : Measure X).real s) ((P b : Measure X).real s) ((t : Measure X).real s)]

/-- Closed trace-distance balls around a state are Borel sets of the trace-norm topology. -/
private lemma measurableSet_traceBall {I : Type} (ρ : State I) (ε : ℝ) (hε : 0 ≤ ε) :
    MeasurableSet {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} := by
  have e : {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} =
      ⋂ k : ℕ, {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} := by
    ext σ
    rw [Set.mem_iInter]
    show traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε ↔
      ∀ k : ℕ, traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))
    unfold traceDist
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h2 : ENNReal.ofReal ε * 2 = ENNReal.ofReal (2 * ε) := by
      rw [mul_comm 2 ε, ENNReal.ofReal_mul hε]
      simp
    rw [h2]
    constructor
    · intro h k
      refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro h
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ by exact_mod_cast hδ)
      refine (h k).le.trans ?_
      have h3 : ENNReal.ofReal (2 * ε) + (δ : ℝ≥0∞) = ENNReal.ofReal (2 * ε + δ) := by
        rw [ENNReal.ofReal_add (by positivity) δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [h3]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  have ho : IsOpen {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
      ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨ρ, 2 * ε + 1 / ((k : ℝ) + 1), by positivity, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ho

private structure PureGaussianModel (n : ℕ) where
  state : State (Occupation (Fin n))
  mean : Fin n ⊕ Fin n → ℝ
  cov : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  gaussian : IsGaussianState state mean cov
  pure : IsPure state

/-- The energy-dependent term in the sample bound is nonnegative on its stated domain. -/
private lemma iteratedLogCost_nonneg (n : ℕ) {E : ℝ} (hE : 16 ≤ E) :
    0 ≤ ((n : ℝ) + Real.log (Real.log (Real.log E))) * Real.log (Real.log E) := by
  have hlo : Real.exp 1 ≤ Real.log E := by
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hE
    rw [h16] at hm
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have hll : 1 ≤ Real.log (Real.log E) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlo
  exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hll)) (by linarith)

/-- Project a law-valued Wigner estimate onto a countable collection of pure
Gaussian models. The projection is measurable in the estimate, including
estimates that are arbitrary probability measures. -/
private theorem pureGaussianDecoder (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ f : ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) → State (Occupation (Fin n)),
       Measurable f ∧ ∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
         (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
         IsPure ρ → IsGaussianState ρ μ S →
         ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n)), tvDist (ν : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
           (multivariateGaussian (WithLp.toLp 2 μ) S) ≤ ε / 10000 →
           traceDist (f ν).coefficients ρ.coefficients ≤ ENNReal.ofReal ε := by
  classical
  by_cases inhabited : Nonempty (PureGaussianModel n)
  · let mean (m : PureGaussianModel n) := WithLp.toLp 2 m.mean
    let cov (m : PureGaussianModel n) := m.cov
    obtain ⟨seq, hseq⟩ := br_pure_tv_dense mean cov (fun i => br_gaussian_posDef i.gaussian)
    let P (i : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
      ⟨multivariateGaussian (mean (seq i)) (cov (seq i)), inferInstance⟩
    have hη : 0 < ε / 10000 := by positivity
    obtain ⟨d, hd, hdec⟩ := countable_tv_decoder P (ε / 10000) hη
    refine ⟨(fun i => (seq i).state) ∘ d, (measurable_of_countable _).comp hd, ?_⟩
    intro ρ μ S hp hG ν hν
    let m : PureGaussianModel n := ⟨ρ, μ, S, hG, hp⟩
    let t : ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
      ⟨multivariateGaussian (WithLp.toLp 2 μ) S, inferInstance⟩
    obtain ⟨i, hi⟩ := hseq m _ hη
    have hi' : tvDist (P i : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (t : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) ≤ ε / 10000 := by
      apply le_of_lt
      change tvDist (P i : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (t : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) < ε / 10000
      have eqtv (p q : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) : tvDist p q = tvDist q p := by
        unfold tvDist
        congr 1
        ext x
        change (∃ T, MeasurableSet T ∧ x = |(p T).toReal - (q T).toReal|) ↔
          ∃ T, MeasurableSet T ∧ x = |(q T).toReal - (p T).toReal|
        constructor <;> rintro ⟨T, hT, heq⟩ <;> exact ⟨T, hT, heq.trans (abs_sub_comm _ _)⟩
      rw [eqtv]
      exact hi
    have hnear := hdec ν t hν ⟨i, hi'⟩
    change tvDist (multivariateGaussian (mean (seq (d ν))) (cov (seq (d ν))))
        (multivariateGaussian (WithLp.toLp 2 μ) S) ≤ 6 * (ε / 10000) at hnear
    have hsmall : tvDist (multivariateGaussian (mean (seq (d ν))) (cov (seq (d ν))))
        (multivariateGaussian (WithLp.toLp 2 μ) S) < 1 / 600 := by linarith
    exact (lemma_B3 (seq (d ν)).state ρ (seq (d ν)).mean μ (seq (d ν)).cov S
      (seq (d ν)).gaussian hG (seq (d ν)).pure hp hsmall).trans
      (ENNReal.ofReal_le_ofReal (by linarith [hnear]))
  · obtain ⟨vac, _, _⟩ := vacuum_isGaussianState n
    refine ⟨fun _ => vac, measurable_const, ?_⟩
    intro ρ μ S hp hG
    exact (inhabited ⟨⟨ρ, μ, S, hG, hp⟩⟩).elim

private theorem pureGaussianUpperBound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ E : ℝ, 16 ≤ E →
      ∃ N : ℕ, (N : ℝ) ≤ C * ((n : ℝ) ^ 2 / ε ^ 2 +
          ((n : ℝ) + Real.log (Real.log (Real.log E))) * Real.log (Real.log E)) ∧
        ∃ Sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)), IsGaussianScheme Sch ∧
          ∃ est : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (State (Occupation (Fin n))),
            IsMarkovKernel est ∧
            ∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
                (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
              IsPure ρ → IsGaussianState ρ μ S →
              (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
              ENNReal.ofReal (2 / 3) ≤ successProb Sch est ρ.coefficients ε := by
  obtain ⟨C, hC, hlearn⟩ := wigner_learning_upper
  refine ⟨C * 10000 ^ 2, by positivity, ?_⟩
  intro n hn ε hε hε1 E hE
  obtain ⟨N, hN, Sch, hSch, est, hest, hsucc⟩ :=
    hlearn n hn (ε / 10000) (by positivity) (by linarith) E hE
  refine ⟨N, hN.trans ?_, Sch, hSch, ?_⟩
  · let L := ((n : ℝ) + Real.log (Real.log (Real.log E))) * Real.log (Real.log E)
    have hL : 0 ≤ L := iteratedLogCost_nonneg n hE
    change C * ((n : ℝ)^2 / (ε / 10000)^2 + L) ≤ (C * 10000^2) * ((n : ℝ)^2 / ε^2 + L)
    have heq : (n : ℝ)^2 / (ε / 10000)^2 = 10000^2 * ((n : ℝ)^2 / ε^2) := by ring
    rw [heq]
    nlinarith [mul_nonneg hC.le hL]
  · obtain ⟨f, hf, hdecode⟩ := pureGaussianDecoder n hε hε1
    refine ⟨est.map f, Kernel.IsMarkovKernel.map _ hf, ?_⟩
    intro ρ μ S hp hG hcov
    apply (hsucc ρ μ S hG hcov).trans
    apply lintegral_mono
    intro x
    dsimp only
    rw [Kernel.map_apply' est hf x (measurableSet_traceBall ρ ε hε.le)]
    apply measure_mono
    intro ν hν
    exact hdecode ρ μ S hp hG ν hν

end

/-- Resource bounds for classical, unrestricted, heterodyne, adaptive Gaussian, and one-mode nonadaptive measurements. -/
theorem solution :
    -- 1. Theorem 2 (classical measurements, passive states): N ≥ c n³/ε²
    (∃ c : ℝ, 0 < c ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 36 →
       ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
         IsClassical P →
         (∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
             (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
           IsPassive ρ → IsGaussianState ρ μ S →
           (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
           ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
         c * ((n : ℝ) ^ 3 / ε ^ 2) ≤ N) ∧
    -- 2. Theorem 3 (arbitrary measurements): N ≥ c n²/ε², and N ≥ c n²/(ε² log(n/ε)) for pure states
    (∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
       ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
         ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
             IsGaussianState ρ 0 S →
             (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
             ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
           c * ((n : ℝ) ^ 2 / ε ^ 2) ≤ N) ∧
         ((∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
             IsPure ρ → IsGaussianState ρ 0 S →
             (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
             ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
           c * ((n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε))) ≤ N)) ∧
    -- 3. Theorem 4 (heterodyne measurements): N ≥ c Ē² n³/ε²
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 0.005 → ∀ E : ℝ, 1 < E →
       ∀ (N : ℕ) (Sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
         (est : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (State (Occupation (Fin n)))),
         IsMarkovKernel est →
         (∀ (t : Fin N) (x : Fin t → EuclideanSpace ℝ (Fin n ⊕ Fin n)),
           IsGaussianMeasurement (Sch.povm t x)
             ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))) →
         (∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
           IsGaussianState ρ 0 S →
           (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
           ENNReal.ofReal (2 / 3) ≤ successProb Sch est ρ.coefficients ε) →
         c * (E ^ 2 * (n : ℝ) ^ 3 / ε ^ 2) ≤ N) ∧
    -- 4. Theorem 5 (pure states, adaptive single-copy Gaussian measurements): N ≤ C (n²/ε² + (n + log log log Ē) log log Ē)
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ E : ℝ, 16 ≤ E →
       ∃ N : ℕ, (N : ℝ) ≤ C * ((n : ℝ) ^ 2 / ε ^ 2 +
           ((n : ℝ) + Real.log (Real.log (Real.log E))) * Real.log (Real.log E)) ∧
         ∃ Sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)), IsGaussianScheme Sch ∧
           ∃ est : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (State (Occupation (Fin n))),
             IsMarkovKernel est ∧
             ∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
                 (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
               IsPure ρ → IsGaussianState ρ μ S →
               (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
               ENNReal.ofReal (2 / 3) ≤ successProb Sch est ρ.coefficients ε) ∧
    -- 5. Theorem 7 (one mode, non-adaptive single-copy Gaussian measurements): N ≥ c Ē/ε² and N ≤ C Ē log Ē/ε²
    ((∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∀ E : ℝ, E₀ ≤ E → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
       ∀ (N : ℕ) (Λ : Type) [MeasurableSpace Λ] (Sch : NonadaptiveGaussianScheme 1 N Λ)
         (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
         IsMarkovKernel est →
         (∀ (ρ : State (Occupation (Fin 1))) (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
           IsGaussianState ρ 0 S →
           (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
           ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε) →
         c * (E / ε ^ 2) ≤ N) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, 2 ≤ E → ∀ ε : ℝ, 0 < ε → ε < 1 →
       ∃ N : ℕ, (N : ℝ) ≤ C * (E * Real.log E / ε ^ 2) ∧
         ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Sch : NonadaptiveGaussianScheme 1 N Λ)
           (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
           IsMarkovKernel est ∧
           ∀ (ρ : State (Occupation (Fin 1))) (μ : Fin 1 ⊕ Fin 1 → ℝ)
               (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
             IsGaussianState ρ μ S →
             (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
             ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε)) :=
  ⟨theorem_2, arbitraryMeasurementBounds, theorem_4, pureGaussianUpperBound, theorem_7⟩
