-- Prove2me | solution 1 for GlobalTheory.BadShare.RxStep.mem_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:37:29.742528+00:00
-- url     : https://prove2.me/submissions/c80cea38-a5a4-44dc-89f8-e2efb8904134

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_4f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RepresentationRootSubgroupExchangeStatement
import Definitions.hex_53.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankLeRootExchange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
noncomputable section
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.RxStep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.RxStep
theorem _root_.solution (L : Lev g N) (u : GG g N) (D : Matrix (Fin N) (Fin N) (ZMod g)) (hu : u.val = 1 + D)
    (h1 : ∀ a b, b ≤ a → D a b = 0)
    (h2 : ∀ a b : Fin N, L.s ≤ a → (a : ℕ) < L.s + L.k → (b : ℕ) = L.s + L.k → D a b = 0) : L.Mem u := by
  refine ⟨⟨fun a => ?_, fun a b hab => ?_⟩, fun _ a b ha hb hc => ?_⟩
  · rw [hu, Matrix.add_apply, h1 a a le_rfl]; simp
  · rw [hu, Matrix.add_apply, h1 a b hab.le, Matrix.one_apply_ne hab.ne']; simp
  · rw [hu, Matrix.add_apply, h2 a b ha hb hc, Matrix.one_apply_ne (by intro e; rw [e] at hb; omega)]; simp
end GlobalTheory.BadShare.RxStep
