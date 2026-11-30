-- Prove2me | solution 1 for P2M_GlobalTheory_T_cdScaleIs_trueScale__ab0e8f20a316
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:26.009655+00:00
-- url     : https://prove2.me/submissions/66923b7a-4fe8-4932-86c5-397e6555f992

import Mathlib
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueScaleIsScale
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_06.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueScaleIsScaleStatement
import Theorems.hex_af.hex_31.Thm_GlobalTheory_Mem_Vol_ScaleExists_trueScale_isScale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ cd : CDHaar, CdScaleIs cd (trueScale cd) := by
  first | exact @GlobalTheory.Mem.Vol.ScaleExists.trueScale_isScale | exact GlobalTheory.Mem.Vol.ScaleExists.trueScale_isScale | (intros; apply GlobalTheory.Mem.Vol.ScaleExists.trueScale_isScale <;> assumption)
end _root_.GlobalTheory.T
