-- Prove2me | solution 2 for GlobalTheory.T.exists_acris_log_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T17:48:10.528736+00:00
-- url     : https://prove2.me/submissions/10a7bcac-ffd5-4caf-a560-62292f216488

import Mathlib
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisLogOneAdd
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
import Definitions.hex_a8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisLogOneAddStatement
import Theorems.hex_af.hex_14.Thm_GlobalTheory_LogU_exists_isLogJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (w : Per.Ainf l), GlobalTheory.LogU.InJ w → ∃ y : Per.Acris l, GlobalTheory.LogU.IsLogJ w y := by
  first | exact @GlobalTheory.LogU.exists_isLogJ | exact GlobalTheory.LogU.exists_isLogJ | (intros; apply GlobalTheory.LogU.exists_isLogJ <;> assumption)
end _root_.GlobalTheory.T
