-- Prove2me | Theorems.hex_09.hex_9d.Thm_GlobalTheory_VolBr_isBallFam_pow_le_encard
-- name    : GlobalTheory.VolBr.isBallFam_pow_le_encard
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:20:15.940211+00:00
-- url     : https://prove2.me/theorems/099dbca2-7c31-5a91-bec4-753e0f74a19a
-- title:
--   Vol Br: is Ball Fam pow le encard
-- statement:
--   The Vol Br construction uses the is Ball Fam pow le encard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeminormBallFamilyPowLeEncardOfLinearIndependent.lean#L9-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeminormBallFamilyPowLeEncardOfLinearIndependent.lean#L9-L56

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_f5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBallFamMonoNegAdd
import Definitions.hex_1e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeminormBallFamilyPowLeEncardOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.VolBr
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.isBallFam_pow_le_encard :
    ∀ (G : Type) [AddCommGroup G] (Λ : AddSubgroup G) (B : ℝ → Set G), IsBallFam Λ B → ∀ (r Q : ℕ) (R : ℝ)
      (v : Fin r → G), 0 ≤ R → LinearIndependent ℤ v → (∀ j, v j ∈ B R) →
      ((Q ^ r : ℕ) : ℕ∞) ≤ (B (r * Q * R)).encard := by sorry
