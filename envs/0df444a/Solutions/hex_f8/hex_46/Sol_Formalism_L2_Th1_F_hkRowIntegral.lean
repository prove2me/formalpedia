-- Prove2me | solution 1 for Formalism.L2.Th1.F.hkRowIntegral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:17:01.013283+00:00
-- url     : https://prove2.me/submissions/9afc136f-3c56-4c22-abe5-aa2f9ad0ad1b

import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_4a.hex_37.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelIntegralValue
import Definitions.hex_a3.hex_e1.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelCellContinuous
import Definitions.hex_91.hex_b0.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelLineZero
import Definitions.hex_45.hex_7c.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_EisensteinS2LimitFormulaOfHkLimit
import Definitions.hex_fd.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_TaylorEvenTheta
import Definitions.hex_74.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_AreaCov
import Definitions.hex_77.hex_b7.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_GoodModelLatticeGen
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Theorems.hex_2d.hex_a6.Thm_Formalism_L2_Th1_F_hecke_kernel_line_integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
theorem solution : HkRowIntegral := by
  first
  | exact Formalism.L2.Th1.F.hecke_kernel_line_integral
  | (intros; exact Formalism.L2.Th1.F.hecke_kernel_line_integral)
  | (apply Formalism.L2.Th1.F.hecke_kernel_line_integral <;> first | assumption | infer_instance)
