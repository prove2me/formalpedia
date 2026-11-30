-- Prove2me | solution 1 for GlobalTheory.WhitCollapse.collapse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T23:42:48.409282+00:00
-- url     : https://prove2.me/submissions/75453de0-7c9b-458e-aefa-321fb656931d

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_27.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleHermitianPairStructureFactsStatement
import Definitions.hex_d0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualIffLatticeVolumeAndPlancherelStatement
import Definitions.hex_ad.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedValuationParitySignCharacterKernelNormStatement
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteNormedAlgebraEqModuleTopology
import Definitions.hex_5c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyMeasAndReps
import Definitions.hex_f7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierEtaleKEqIntegralPartialFourier
import Definitions.hex_8b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TruncatedWhittakerIntegralEqVolumeMulIntegralPer
import Theorems.hex_1c.hex_40.Thm_GlobalTheory_WhitCollapse_norm_eta
import Theorems.hex_30.hex_4c.Thm_GlobalTheory_WhitCollapse_measurable_etaK
import Theorems.hex_bf.hex_4f.Thm_GlobalTheory_FourKFub_psiK_add
import Theorems.hex_82.hex_ad.Thm_GlobalTheory_FourKFub_psiK_continuous
import Theorems.hex_f8.hex_f0.Thm_GlobalTheory_FourKFub_secondCountableK
import Theorems.hex_21.hex_7e.Thm_GlobalTheory_JR_EtMeas_top_facts
import Theorems.hex_8d.hex_c4.Thm_GlobalTheory_T_etaleHermitianPair_structure_facts
import Theorems.hex_7a.hex_1b.Thm_GlobalTheory_T_selfDual_iff_lattice_volume_and_plancherel_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.WhitCollapse
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
namespace GlobalTheory.WhitCollapse
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (ψ : AddChar F ℂ), IsStdChar ψ → ∀ (μK : Measure A.K), μK.IsAddHaarMeasure → ∀ (φ' : A.K × A.K → ℂ), IsTest φ' → ∀ (a : A.K) (c : F), c ≠ 0 → ∫ z in {z : A.K | c • z ∈ A.OK}, (∫ t, (∫ b, φ' (b, t) * A.psiK ψ (t * z * b) ∂μK) * A.etaK t ∂μK) * A.psiK ψ (-(a * z)) ∂μK = (((μK {z : A.K | c • z ∈ A.OK}).toReal : ℝ) : ℂ) * ∫ t, (∫ b, φ' (b, t) * Set.indicator {y : A.K | ∀ x : A.K, c • x ∈ A.OK → A.psiK ψ (x * y) = 1} (fun _ => (1 : ℂ)) (t * b - a) ∂μK) * A.etaK t ∂μK := by
  intro F E _ _ _ _ U A ψ hψ μK hμ φ' hφ a c hc
  have := U.charZero; have := U.ultraF; have := U.lcF
  haveI := GlobalTheory.FourKFub.secondCountableK A
  obtain ⟨_, _, _, _, -⟩ := GlobalTheory.JR.EtMeas.top_facts F A.K
  obtain ⟨-, -, hnd, -, -, -, -, -, -, hOKo, hOKc, R, hR⟩ := GlobalTheory.T.etaleHermitianPair_structure_facts F E A
  have hψc := GlobalTheory.FourKFub.psiK_continuous A ψ hψ
  have hηm := measurable_etaK A
  have hφc : Continuous φ' := hφ.1.continuous
  let M : AddSubgroup A.K := R.toAddSubgroup.comap (DistribMulAction.toAddMonoidHom A.K c)
  have hMset : (M : Set A.K) = {z : A.K | c • z ∈ A.OK} := by
    ext z
    show c • z ∈ (R : Set A.K) ↔ c • z ∈ A.OK
    rw [hR]
  have hMo : IsOpen (M : Set A.K) := by rw [hMset]; exact hOKo.preimage (continuous_const_smul c)
  have hMc : IsCompact (M : Set A.K) := by
    rw [hMset]
    have : {z : A.K | c • z ∈ A.OK} = (fun z : A.K => c⁻¹ • z) '' A.OK := by
      ext z; constructor
      · intro h; exact ⟨c • z, h, by simp [smul_smul, inv_mul_cancel₀ hc]⟩
      · rintro ⟨w, hw, rfl⟩
        show c • c⁻¹ • w ∈ A.OK
        simpa [smul_smul, mul_inv_cancel₀ hc] using hw
    rw [this]; exact hOKc.image (continuous_const_smul _)
  have hMm : MeasurableSet (M : Set A.K) := hMo.measurableSet
  have hMcl : IsClosed (M : Set A.K) := hMc.isClosed
  set χ : A.K → ℂ := (M : Set A.K).indicator (fun _ => 1) with hχdef
  have hχc : Continuous χ := IsClopen.continuous_indicator ⟨hMcl, hMo⟩ continuous_const
  let K0 : A.K × (A.K × A.K) → ℂ := fun q =>
    χ q.1 * φ' (q.2.2, q.2.1) * A.psiK ψ (q.2.1 * q.1 * q.2.2) * A.psiK ψ (-(a * q.1))
  have hK0c : Continuous K0 := by fun_prop
  have hK0s : HasCompactSupport K0 := by
    refine HasCompactSupport.intro (hMc.prod (hφ.2.isCompact.image continuous_swap)) ?_
    rintro ⟨z, t, b⟩ hq
    simp only [Set.mem_prod, not_and_or] at hq
    rcases hq with hz | hp
    · simp [K0, χ, hz]
    · have : φ' (b, t) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp ⟨(b, t), h, rfl⟩)
      simp [K0, this]
  have hK0i : Integrable K0 (μK.prod (μK.prod μK)) := hK0c.integrable_of_hasCompactSupport hK0s
  let H : A.K × (A.K × A.K) → ℂ := fun q => K0 q * A.etaK q.2.1
  have hH : Integrable H (μK.prod (μK.prod μK)) :=
    hK0i.mul_bdd (c := 1) (hηm.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun q => (norm_eta _).le)

  have hsymm : (Algebra.traceForm F A.K).IsSymm := ⟨fun x y => by simp [mul_comm]⟩
  have hI := fun y => ((GlobalTheory.T.selfDual_iff_lattice_volume_and_plancherel_alt F E ψ hψ A.K (Algebra.traceForm F A.K) hsymm hnd μK hμ).1 M hMo hMc).2 y
  set N : Set A.K := {y : A.K | ∀ x : A.K, c • x ∈ A.OK → A.psiK ψ (x * y) = 1} with hNdef
  have hN : {y | ∀ x ∈ M, ψ (Algebra.traceForm F A.K x y) = 1} = N := by
    ext y
    simp only [Set.mem_setOf_eq, N, Algebra.traceForm_apply]
    constructor
    · intro h x hx; exact h x (by rw [← SetLike.mem_coe, hMset]; exact hx)
    · intro h x hx; exact h x (by rw [← SetLike.mem_coe, hMset] at hx; exact hx)
  set vol : ℂ := (((μK (M : Set A.K)).toReal : ℝ) : ℂ) with hvol
  let Q : A.K × A.K → ℂ := fun p => vol * (φ' (p.2, p.1) * N.indicator (fun _ => (1 : ℂ)) (p.1 * p.2 - a) * A.etaK p.1)
  have h3 : ∀ p : A.K × A.K, ∫ z, H (z, p) ∂μK = Q p := by
    rintro ⟨t, b⟩
    have e1 : ∀ z, H (z, (t, b)) = (φ' (b, t) * A.etaK t) *
        (M : Set A.K).indicator (fun z => ψ (Algebra.traceForm F A.K z (t * b - a))) z := by
      intro z
      by_cases hz : z ∈ (M : Set A.K)
      · rw [Set.indicator_of_mem hz]
        simp only [H, K0, χ, Set.indicator_of_mem hz, Algebra.traceForm_apply]
        have : A.psiK ψ (t * z * b) * A.psiK ψ (-(a * z)) = ψ (Algebra.trace F A.K (z * (t * b - a))) := by
          rw [← GlobalTheory.FourKFub.psiK_add]; simp only [Et.psiK]; congr 2; ring
        linear_combination (φ' (b, t) * A.etaK t) * this
      · simp [H, K0, χ, hz]
    simp_rw [e1]
    rw [integral_const_mul, integral_indicator hMm, hI, hN]
    simp only [Q]
    by_cases hy : t * b - a ∈ N
    · simp [Set.indicator_of_mem hy, vol]; ring
    · simp [Set.indicator_of_notMem hy]
  have hQi : Integrable Q (μK.prod μK) :=
    (hH.integral_prod_right (f := H)).congr (Eventually.of_forall h3)
  rw [← hMset, ← integral_indicator hMm]
  trans ∫ z, ∫ p, H (z, p) ∂(μK.prod μK) ∂μK
  · refine integral_congr_ae ?_
    filter_upwards [hH.prod_right_ae] with z hz
    rw [integral_prod _ hz]
    by_cases hzM : z ∈ (M : Set A.K)
    · rw [Set.indicator_of_mem hzM, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [H, K0, χ, Set.indicator_of_mem hzM]
      rw [← integral_mul_const, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      simp only
      ring
    · simp [Set.indicator_of_notMem hzM, H, K0, χ]
  rw [integral_integral_swap (f := fun z p => H (z, p)) hH]
  simp_rw [h3]
  rw [integral_prod Q hQi, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Q, vol]
  rw [← integral_mul_const, ← integral_const_mul]
end GlobalTheory.WhitCollapse
