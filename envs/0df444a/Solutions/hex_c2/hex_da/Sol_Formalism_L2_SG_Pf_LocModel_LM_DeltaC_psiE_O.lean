-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.LM.DeltaC.psiE_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:28.989737+00:00
-- url     : https://prove2.me/submissions/5e4c8b54-5e28-4e01-a43a-37c2379d8da6

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_47.hex_5a.Thm_Formalism_L2_SG_Pf_LocModel_LM_DeltaC_norm_le_one_of_isIntegral_zl
import Theorems.hex_57.hex_e8.Thm_Formalism_L2_SG_Pf_LocModel_LM_DeltaC_isIntegral_zl
import Theorems.hex_13.hex_06.Thm_Formalism_L2_SG_Pf_LocModel_LM_DeltaC_trace_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_c2.Thm_PI_ProdFormulaE_Base_trace_tower
import Theorems.hex_2f.hex_48.Thm_PI_ProdFormulaE_Frac_den_eq_one_of_norm_le_one
import Theorems.hex_c0.hex_9e.Thm_PI_ProdFormulaE_Frac_exp_two_pi_of_den_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM Formalism.L2.SG.Pf.LocModel.LM.DeltaC
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S.Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.L2.SG.Pf.LocModel.LM.DeltaC
theorem _root_.solution (L : LocAt F E sig p) {y : L.Ep} (hy : y ∈ L.O) : L.psiE y = 1 := by
  haveI := L.ellPrime
  obtain ⟨a, ⟨n, hn⟩, hTa, he⟩ := L.psiE_def y
  rw [he]
  refine PI.ProdFormulaE.Frac.exp_two_pi_of_den_eq_one (PI.ProdFormulaE.Frac.den_eq_one_of_norm_le_one hn ?_ hTa)
  rw [PI.ProdFormulaE.Base.trace_tower L y]
  letI := ((algebraMap ℚ_[resChar p] L.Fp).comp (algebraMap ℤ_[resChar p] ℚ_[resChar p])).toAlgebra
  haveI : IsScalarTower ℤ_[resChar p] ℚ_[resChar p] L.Fp := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := L.qlFin
  exact norm_le_one_of_isIntegral_zl (Algebra.isIntegral_trace (isIntegral_zl L (trace_mem L hy)))
end Formalism.L2.SG.Pf.LocModel.LM.DeltaC
