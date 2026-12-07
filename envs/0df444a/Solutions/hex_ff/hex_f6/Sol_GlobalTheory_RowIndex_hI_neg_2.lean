-- Prove2me | solution 2 for GlobalTheory.RowIndex.hI_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:24:13.707085+00:00
-- url     : https://prove2.me/submissions/fc4eaae6-fef6-4d3e-95db-88a90f224a70

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_RightRegFund_map_mul
import Theorems.hex_31.hex_42.Thm_GlobalTheory_RightRegFund_map_one
import Theorems.hex_49.hex_c1.Thm_GlobalTheory_RowIndex_hI_smul
import Theorems.hex_01.hex_92.Thm_GlobalTheory_RowIndex_sigI_hI
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open GlobalTheory.RowLev GlobalTheory.RowLev.Inhab IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution (x y : I.Lf) : hI (-x) y = -hI x y := by
  rw [← sigI_hI, ← neg_one_smul (IntAf I.F I.E) x, hI_smul, map_mul, sigI_hI, map_neg, map_one, neg_one_mul]
end GlobalTheory.RowIndex
