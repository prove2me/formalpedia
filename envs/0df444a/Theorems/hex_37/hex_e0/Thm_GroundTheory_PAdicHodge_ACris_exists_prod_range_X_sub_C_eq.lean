-- Prove2me | Theorems.hex_37.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_exists_prod_range_X_sub_C_eq
-- name    : GroundTheory.PAdicHodge.ACris.exists_prod_range_X_sub_C_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:06:53.004755+00:00
-- url     : https://prove2.me/theorems/37e05c79-538e-5a54-a1af-86ed4b29b44a
-- title:
--   ACris: exists prod range X sub C eq
-- statement:
--   The ACris construction uses the exists prod range X sub C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqFixed.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqFixed.lean#L48-L57

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p

theorem GroundTheory.PAdicHodge.ACris.exists_prod_range_X_sub_C_eq :
    ∃ G : ℤ[X], ∏ a ∈ Finset.range p, (X - C ((a : ℕ) : ℤ)) = X ^ p - X + C (p : ℤ) * G := by sorry
