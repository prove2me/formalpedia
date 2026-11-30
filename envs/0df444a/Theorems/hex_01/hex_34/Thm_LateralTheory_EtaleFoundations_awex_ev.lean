-- Prove2me | Theorems.hex_01.hex_34.Thm_LateralTheory_EtaleFoundations_awex_ev
-- name    : LateralTheory.EtaleFoundations.awex_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:37.960962+00:00
-- url     : https://prove2.me/theorems/0134b2fd-bc0b-5f6e-a2c4-43b12e519f54
-- title:
--   Etale Foundations: awex ev
-- statement:
--   The Etale Foundations construction uses the awex ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsHolds.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsHolds.lean#L110-L117

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_98.hex_63.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupCochainExistsForPairing
import Definitions.hex_7f.hex_48.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupCochainExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.awex_ev {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ}
    (a : ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + n = s → ∀ U : Scheme.{0}, Sx E p U → Sec (I.X s) U)
    (ha : ∀ p s h (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), Sec.res g (a p s h U x) = a p s h V (x.res g))
    (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (awexCochain a ha) p s h U x = a p s h U x := by sorry
