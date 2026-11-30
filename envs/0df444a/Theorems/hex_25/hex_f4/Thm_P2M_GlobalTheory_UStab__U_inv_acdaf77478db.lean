-- Prove2me | Theorems.hex_25.hex_f4.Thm_P2M_GlobalTheory_UStab__U_inv_acdaf77478db
-- name    : P2M_GlobalTheory_UStab__U_inv_acdaf77478db
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:54.918209+00:00
-- url     : https://prove2.me/theorems/25f44a91-6cd9-5728-b4cf-fd5b2fad363d
-- title:
--   P2 M Global Theory UStab  U inv acdaf77478db: P2 M Global Theory UStab  U inv acdaf77478db
-- statement:
--   The P2 M Global Theory UStab  U inv acdaf77478db construction uses the P2 M Global Theory UStab  U inv acdaf77478db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L76-L78

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UStab
open GlobalTheory.HermCSA
open scoped TensorProduct
variable {R : Type} [Ring R] (σ : R →+ R)

theorem P2M_GlobalTheory_UStab__U_inv_acdaf77478db (hm : ∀ x y, σ (x * y) = σ y * σ x) (hi : ∀ x, σ (σ x) = x) (u : Rˣ) :
    σU σ hm hi u⁻¹ = (σU σ hm hi u)⁻¹ := by sorry

alias «GlobalTheory».«UStab».«σU_inv» := P2M_GlobalTheory_UStab__U_inv_acdaf77478db
