-- Prove2me | Theorems.hex_0d.hex_d1.Thm_LateralTheory_EtaleFoundations_ExactIffPf_exact_iff
-- name    : LateralTheory.EtaleFoundations.ExactIffPf.exact_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:42.873602+00:00
-- url     : https://prove2.me/theorems/0dd1ea8e-bc0b-5801-b3ae-fc87950dedaa
-- title:
--   Exact Iff Pf: exact iff
-- statement:
--   The Exact Iff Pf construction uses the exact iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafShortComplexExactIffLocalLiftsHolds.lean#L34-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafShortComplexExactIffLocalLiftsHolds.lean#L34-L67

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_3a.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocallyLifts
import Definitions.hex_28.hex_6d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocalLiftsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ExactIffPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.ExactIffPf.exact_iff (S : ShortComplex (Shv R)) : S.Exact ↔ ∀ U (b : Sec S.X₂ U), Sec.map S.g b = 0 →
    Loc U fun V g => ∃ a : Sec S.X₁ V, Sec.map S.f a = Sec.res g b := by sorry
