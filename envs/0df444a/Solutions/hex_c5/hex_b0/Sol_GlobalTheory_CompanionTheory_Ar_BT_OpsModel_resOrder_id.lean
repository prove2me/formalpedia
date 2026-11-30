-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.resOrder_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:56:41.120027+00:00
-- url     : https://prove2.me/submissions/cfc90a24-4c82-49ef-9043-a1998880b327

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
import Theorems.hex_fe.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_mem_resOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
namespace GlobalTheory.CompanionTheory.Ar.BT.OpsModel
theorem _root_.solution (A : Subalgebra R (T → R)) : resOrder (MonoidHom.id T) A = A := by
  ext g
  rw [mem_resOrder]
  exact ⟨fun ⟨f, hf, e⟩ => e ▸ hf, fun hg => ⟨g, hg, rfl⟩⟩
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
