-- Prove2me | solution 1 for GlobalTheory.T.isZModTorsorFiniteProjective_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:11.242174+00:00
-- url     : https://prove2.me/submissions/224a1da3-78f9-4add-8482-7acc5af7b6b9

import Mathlib
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff
import Definitions.hex_66.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChangeStatement
import Theorems.hex_b6.hex_b3.Thm_GlobalTheory_LocAcyc_isZModTorsor_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B B' D : Type) [CommRing B] [CommRing B'] [CommRing D] [Algebra B B'] [Algebra B D]
    (q : ℕ), 0 < q → ∀ (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D)),
    GlobalTheory.LocAcyc.IsZModTorsor B D q act →
    ∃ act' : Multiplicative (ZMod q) →* ((B' ⊗[B] D) ≃ₐ[B'] (B' ⊗[B] D)),
      (∀ (g : Multiplicative (ZMod q)) (b : B') (x : D), act' g (b ⊗ₜ[B] x) = b ⊗ₜ[B] act g x) ∧
      GlobalTheory.LocAcyc.IsZModTorsor B' (B' ⊗[B] D) q act' := by
  first | (exact @GlobalTheory.LocAcyc.isZModTorsor_baseChange) | (exact GlobalTheory.LocAcyc.isZModTorsor_baseChange) | (intros; apply GlobalTheory.LocAcyc.isZModTorsor_baseChange  <;> assumption)
end _root_.GlobalTheory.T
