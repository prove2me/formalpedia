-- Prove2me | solution 1 for MassDataIdxSteps.sgnV_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:03:37.689894+00:00
-- url     : https://prove2.me/submissions/d5148e92-4914-403c-9443-6cf7e2172329

import Definitions.hex_23.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVIteOne
import Definitions.hex_9a.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_AdelicLatticeToLocalLattices
import Definitions.hex_6f.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MatRMulMatC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (s : IdxD D) : sgnV X p s * sgnV X p s = 1 := by
  unfold sgnV
  split <;> norm_num
end MassDataIdxSteps
