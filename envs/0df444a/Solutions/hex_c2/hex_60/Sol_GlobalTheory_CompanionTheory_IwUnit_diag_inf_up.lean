-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.diag_inf_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:41:59.910156+00:00
-- url     : https://prove2.me/submissions/6607c573-88d9-4b7a-a8a9-486bf7558994

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_CompanionTheory_IwUnit_eq_one_of_entries
import Theorems.hex_65.hex_02.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_diagSub
import Theorems.hex_61.hex_24.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_upSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution : (diagSub : Subgroup (GL (Fin n) L)) ⊓ upSub = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun g hg =>
    eq_one_of_entries (mem_diagSub.1 hg.1) (mem_upSub.1 hg.2).2
end GlobalTheory.CompanionTheory.IwUnit
