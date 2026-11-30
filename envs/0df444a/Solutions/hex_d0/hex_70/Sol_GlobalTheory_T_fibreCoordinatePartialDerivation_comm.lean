-- Prove2me | solution 1 for GlobalTheory.T.fibreCoordinatePartialDerivation_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:53.741987+00:00
-- url     : https://prove2.me/submissions/784f5133-ce29-4de6-9478-482664615636

import Mathlib
import Definitions.hex_f0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCoordinatePartialDerivationComm
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_c5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCoordinatePartialDerivationCommStatement
import Theorems.hex_10.hex_f9.Thm_GlobalTheory_AnPer_dw_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TopologicalSpace CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : Type) [Fintype I] (g : ℕ) (W : Opens (Tot I g)) (a b : Fin g) (x : Hol W), dw a (dw b x) = dw b (dw a x) := by
  first | exact @GlobalTheory.AnPer.dw_comm | exact GlobalTheory.AnPer.dw_comm | (intros; apply GlobalTheory.AnPer.dw_comm <;> assumption)
end _root_.GlobalTheory.T
