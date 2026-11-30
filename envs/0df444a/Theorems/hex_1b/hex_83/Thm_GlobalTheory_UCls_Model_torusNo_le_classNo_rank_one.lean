-- Prove2me | Theorems.hex_1b.hex_83.Thm_GlobalTheory_UCls_Model_torusNo_le_classNo_rank_one
-- name    : GlobalTheory.UCls.Model.torusNo_le_classNo_rank_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:42:57.538118+00:00
-- url     : https://prove2.me/theorems/1b83a927-96e9-4479-9d3d-41ab3ace7613
-- title:
--   Model: torus No le class No rank one
-- statement:
--   The Model construction uses the torus No le class No rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorusNoLeClassNoRankOne.lean#L147-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorusNoLeClassNoRankOne.lean#L147-L162

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ)

theorem GlobalTheory.UCls.Model.torusNo_le_classNo_rank_one (G : Matrix (Fin 1) (Fin 1) E) (hG : G.det ≠ 0) (L : Set (Fin 1 → E)) :
    torusNo c G L M ≤ classNo c G L M := by sorry
