-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.schur_GM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:43:43.557289+00:00
-- url     : https://prove2.me/submissions/aad06a00-a64b-4730-8e31-36311e30d0f1

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Theorems.hex_62.hex_36.Thm_CompanionTheory_D_gk_FinalFormK_isHaarOn_map
import Theorems.hex_90.hex_64.Thm_CompanionTheory_D_Upq_ModEx_MG_measurableEmbedding_toM
import Theorems.hex_9e.hex_f3.Thm_CompanionTheory_LimBd_SchurHpk_threeDimData_schurH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution {U : URep k r} (hU : U.DS) : ∃ d : ℝ, 0 < d ∧ ∀ v w v' w' : U.R.H,
    ∫ g : GM k r, ⟪w, U.R.σ g.mat v⟫_ℂ * star ⟪w', U.R.σ g.mat v'⟫_ℂ ∂haar = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ) := by
  obtain ⟨ε, μ, h⟩ := hU
  obtain ⟨d, hd, hS⟩ := CompanionTheory.LimBd.SchurHpk.threeDimData_schurH k r ε μ U.R.H U.R.σ _ h.1 h.2 isHaarOn_map
  refine ⟨d, hd, fun v w v' w' => ?_⟩
  rw [← (hS v w v' w').2, (MG.measurableEmbedding_toM (hG := hGG k r)).integral_map]
  rfl
end CompanionTheory.D.gk.FinalFormK
