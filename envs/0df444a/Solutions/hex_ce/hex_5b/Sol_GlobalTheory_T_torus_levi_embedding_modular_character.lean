-- Prove2me | solution 1 for GlobalTheory.T.torus_levi_embedding_modular_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:34:32.801849+00:00
-- url     : https://prove2.me/submissions/baf27278-5f87-4cf5-871b-cabf46099641

import Mathlib
import Definitions.hex_42.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLeviEmbeddingModularCharacter
import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLeviEmbeddingModularCharacterStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_97.hex_ef.Thm_GlobalTheory_IndJacBlock_torus_levi_embedding_modulus_half
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (d : ℕ) (h2 : 2 ≤ d) (x : kˣ),
    leviEmb k (place3 h2) (tor3 k d (x, 1)) = GlobalTheory.JacBlock₂.diagFirst x ∧
    (deltaHalf k (fun j : Fin 3 => Fin (sz3 d j)) (tor3 k d (x, 1)) : ℂ) = GlobalTheory.SplitFlip.apow x (((d : ℂ) - 1) / 2) := by
  first | exact @GlobalTheory.IndJacBlock.torus_levi_embedding_modulus_half | exact GlobalTheory.IndJacBlock.torus_levi_embedding_modulus_half | (intros; apply GlobalTheory.IndJacBlock.torus_levi_embedding_modulus_half <;> assumption)
end _root_.GlobalTheory.T
