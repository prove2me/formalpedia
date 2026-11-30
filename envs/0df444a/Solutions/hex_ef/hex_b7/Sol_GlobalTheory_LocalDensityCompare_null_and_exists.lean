-- Prove2me | solution 1 for GlobalTheory.LocalDensityCompare.null_and_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:47.262049+00:00
-- url     : https://prove2.me/submissions/536d4b64-998b-43b4-92ad-275903b1269d

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibOfZero
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_6e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplitStatement
import Definitions.hex_01.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInertStatement
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplitStatement
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExistsStatement
import Definitions.hex_a8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpenStatement
import Definitions.hex_95.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExtStatement
import Definitions.hex_9e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCompactOpenUnitsSubgroupContinuousSqrtStatement
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddHaarMapSmulOfNormEqOneStatement
import Definitions.hex_70.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureEqZeroOfFiniteInterLinesStatement
import Definitions.hex_74.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AveragedFibreMeasureComplFibreEqZeroStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HaarDisintegrationAveragedFibreMeasuresStatement
import Definitions.hex_82.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegrableContinuousOnAveragedFibreIntegralStatement
import Definitions.hex_f5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyUnivOfNullConeStatement
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContDensityOnEqFibreMassStatement
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_LocalDensityCompare_modTop
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_LocalDensityCompare_topRing
import Theorems.hex_e2.hex_73.Thm_GlobalTheory_LocalDensityCompare_lcs
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_LocalDensityCompare_continuous_q
import Theorems.hex_fd.hex_2b.Thm_GlobalTheory_LocalDensityCompare_q_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_09.Thm_GlobalTheory_AdelicUnitaryTop_properSpace_adicCompletion
import Theorems.hex_fd.hex_65.Thm_GlobalTheory_T_averagedFibreMeasure_compl_fibre_eq_zero
import Theorems.hex_69.hex_84.Thm_GlobalTheory_T_exists_compact_open_units_subgroup_continuous_sqrt
import Theorems.hex_a1.hex_57.Thm_GlobalTheory_T_haar_disintegration_averagedFibreMeasures
import Theorems.hex_c5.hex_b8.Thm_GlobalTheory_T_hermitian_form_finite_zeros_on_line_cmExt
import Theorems.hex_80.hex_ca.Thm_GlobalTheory_T_integrable_continuousOn_averagedFibreIntegral
import Theorems.hex_4c.hex_83.Thm_GlobalTheory_T_map_smul_addHaar_of_norm_eq_one
import Theorems.hex_7c.hex_64.Thm_P2M_GlobalTheory_T_measure_eq_zero_of_finite_inter_lines__6259a2ae9d61


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LocalDensityCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.LocalDensityCompare
theorem _root_.solution (hσ : IsCMExt F E σ) (hM : 1 ≤ M) (hJ : IsHermND σ J)
    (μ : Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)) (hμ : μ.IsAddHaarMeasure)
    (ν : Measure (Fv F v)) (hν : ν.IsAddHaarMeasure) :
    μ {X | qR (Fv F v) σ J (X 0) = 0} = 0 ∧
    ∃ fib, IsFibreFamily μ (fun X => qR (Fv F v) σ J (X 0)) id Set.univ ν {c | c ≠ 0} fib := by
  haveI := modTop (E := E) v
  haveI := topRing (E := E) v
  obtain ⟨h1, h2, h3⟩ := lcs (E := E) v
  haveI := GlobalTheory.AdelicUnitaryTop.properSpace_adicCompletion F v
  letI := nontrivNormed v
  haveI : BorelSpace (Fv F v) := ⟨rfl⟩
  haveI : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
  have hq := continuous_q v σ J
  have hnull : μ {X | qR (Fv F v) σ J (X 0) = 0} = 0 := by
    obtain ⟨y, hy⟩ := GlobalTheory.T.hermitian_form_finite_zeros_on_line_cmExt F E σ hσ M hM J hJ (Fv F v)
    exact GlobalTheory.T.measure_eq_zero_of_finite_inter_lines' (Fv F v) _ μ _ (isClosed_eq hq continuous_const).measurableSet (fun _ => y)
      fun x => hy (x 0)
  refine ⟨hnull, ?_⟩
  haveI : CharZero (Fv F v) := charZero_of_injective_ringHom (algebraMap F (Fv F v)).injective
  obtain ⟨U, s, hs⟩ := GlobalTheory.T.exists_compact_open_units_subgroup_continuous_sqrt (Fv F v) two_ne_zero
  refine ⟨GlobalTheory.QuadFibre.fibOf μ ν (fun X => qR (Fv F v) σ J (X 0)) U s, fun b => ?_,
    fun φ hφ => ?_, fun φ h1 h2 _ => ?_⟩
  · rw [Set.inter_univ]
    exact GlobalTheory.T.averagedFibreMeasure_compl_fibre_eq_zero (Fv F v) _ μ ν _ hq (q_smul v σ J) U s hs b
  · rw [Measure.restrict_univ]
    exact GlobalTheory.T.haar_disintegration_averagedFibreMeasures (Fv F v) _ μ ν _ hq (q_smul v σ J) U s hs (GlobalTheory.T.map_smul_addHaar_of_norm_eq_one (Fv F v) _ μ) hnull φ hφ
  · exact GlobalTheory.T.integrable_continuousOn_averagedFibreIntegral (Fv F v) _ μ ν _ hq (q_smul v σ J) U s hs φ h1 h2
end GlobalTheory.LocalDensityCompare
