-- Prove2me | solution 1 for GlobalTheory.BadShare.RxStep.exists_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:29.096885+00:00
-- url     : https://prove2.me/submissions/9610a9eb-7d7b-4226-ae64-a0772c1ff4da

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
namespace GlobalTheory.BadShare.RxStep
theorem _root_.solution {F : Type} [Field F] {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ∃ Q : GL (Fin N) F, ∀ (u : GL (Fin N) F) a b, (Q * u * Q⁻¹).val a b = u.val (σ a) (σ b) := by
  refine ⟨⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix, ?_, ?_⟩, ?_⟩
  · rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]; simp
  · rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]; simp
  · intro u a b
    show (σ.toPEquiv.toMatrix * u.val * σ.symm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) F) a b = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    simp
end GlobalTheory.BadShare.RxStep
