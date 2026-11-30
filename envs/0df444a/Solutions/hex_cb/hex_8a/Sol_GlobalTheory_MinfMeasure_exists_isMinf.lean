-- Prove2me | solution 1 for GlobalTheory.MinfMeasure.exists_isMinf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:17:23.811529+00:00
-- url     : https://prove2.me/submissions/047428b0-ac7f-4e07-a329-8c0313f90821

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_ea.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMinfOfDensity
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaarStatement
import Definitions.hex_06.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMinf
import Theorems.hex_23.hex_eb.Thm_GlobalTheory_MinfMeasure_exists_isMinf_of_cd
import Theorems.hex_64.hex_d5.Thm_GlobalTheory_T_nonempty_compactDualHaar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR MeasureTheory
open GlobalTheory GlobalTheory.MinfMeasure
namespace GlobalTheory.MinfMeasure
theorem _root_.solution : ∀ p q : ℕ, ∃ m : Measure (UpqT p q), Lev.IsMinf m :=
  exists_isMinf_of_cd GlobalTheory.T.nonempty_compactDualHaar
end GlobalTheory.MinfMeasure
