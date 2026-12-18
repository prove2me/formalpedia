-- Prove2me | solution 1 for GlobalTheory.T.etaleDieudonneTranspose_eq_rigidifiedExtensionPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:09:05.95675+00:00
-- url     : https://prove2.me/submissions/c8b85c7f-626f-4039-9f5a-b1f5e237dc40

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeEqRigidifiedExtensionPull
import Definitions.hex_6e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRedDual
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeEqRigidifiedExtensionPullStatement
import Theorems.hex_79.hex_d5.Thm_GlobalTheory_Dieu_EtFromConn_red_of_isTr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.Dieu.EtFromConn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B : Base p (fun _ _ G => G.IsConn)) (k k' : Type) [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p] [PerfectRing k' p] (σ : k →+* k') (G' : PDivGroup p k') (G : PDivGroup p k) (h' : G'.IsEt) (h : G.IsEt) (s : SemiHom σ G' G) (l : Mod B G h) (l' : Mod B G' h'), IsTr B σ h' h s l l' → red B G' h' l' = s.rig (red B G h l) := by
  first | exact @GlobalTheory.Dieu.EtFromConn.red_of_isTr | exact GlobalTheory.Dieu.EtFromConn.red_of_isTr | (intros; apply GlobalTheory.Dieu.EtFromConn.red_of_isTr <;> assumption)
end _root_.GlobalTheory.T
