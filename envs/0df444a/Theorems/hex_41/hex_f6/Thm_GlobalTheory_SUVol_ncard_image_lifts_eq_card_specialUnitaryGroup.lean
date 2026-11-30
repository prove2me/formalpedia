-- Prove2me | Theorems.hex_41.hex_f6.Thm_GlobalTheory_SUVol_ncard_image_lifts_eq_card_specialUnitaryGroup
-- name    : GlobalTheory.SUVol.ncard_image_lifts_eq_card_specialUnitaryGroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:26:39.792206+00:00
-- url     : https://prove2.me/theorems/41f6bff7-6782-426c-bf81-d8015b8e36fa
-- title:
--   SUVol: ncard image lifts eq card special Unitary Group
-- statement:
--   The SUVol construction uses the ncard image lifts eq card special Unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorLowerBound.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorLowerBound.lean#L9-L48

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Definitions.hex_af.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.SUVol
open Matrix
open GlobalTheory GlobalTheory.SUVol

theorem GlobalTheory.SUVol.ncard_image_lifts_eq_card_specialUnitaryGroup {O : Type*} [CommRing O] (w : Ideal O)
    [StarRing (O ⧸ w)] (c : O → O)
    (hc : ∀ x, star (Ideal.Quotient.mk w x) = Ideal.Quotient.mk w (c x)) (r : ℕ) :
    Set.ncard ((fun g : Matrix (Fin r) (Fin r) O => g.map (Ideal.Quotient.mk w)) ''
      {g | g.det - 1 ∈ w ∧ ∀ a b, (gᵀ * g.map c - 1) a b ∈ w}) =
      Nat.card (Matrix.specialUnitaryGroup (Fin r) (O ⧸ w)) := by sorry
