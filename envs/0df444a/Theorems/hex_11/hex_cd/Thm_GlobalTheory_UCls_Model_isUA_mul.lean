-- Prove2me | Theorems.hex_11.hex_cd.Thm_GlobalTheory_UCls_Model_isUA_mul
-- name    : GlobalTheory.UCls.Model.isUA_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:42:11.036004+00:00
-- url     : https://prove2.me/theorems/11cd29a3-4b1f-4235-b3dc-cc2ff63310ec
-- title:
--   Model: is UA mul
-- statement:
--   The Model construction uses the is UA mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorusNoLeClassNoRankOne.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorusNoLeClassNoRankOne.lean#L14-L17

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

theorem GlobalTheory.UCls.Model.isUA_mul {g h : Matrix (Fin n) (Fin n) (RA F E)} (hg : IsUA c G g) (hh : IsUA c G h) :
    IsUA c G (g * h) := by sorry
