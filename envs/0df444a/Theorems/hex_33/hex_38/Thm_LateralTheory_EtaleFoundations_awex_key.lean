-- Prove2me | Theorems.hex_33.hex_38.Thm_LateralTheory_EtaleFoundations_awex_key
-- name    : LateralTheory.EtaleFoundations.awex_key
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:53.612854+00:00
-- url     : https://prove2.me/theorems/3338e158-bd23-5094-a387-e633f64d33a3
-- title:
--   Etale Foundations: awex key
-- statement:
--   The Etale Foundations construction uses the awex key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsHolds.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsHolds.lean#L101-L108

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

theorem LateralTheory.EtaleFoundations.awex_key {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ}
    (a : ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + n = s → ∀ U : Scheme.{0}, Sx E p U → Sec (I.X s) U)
    (ha : ∀ p s h (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), Sec.res g (a p s h U x) = a p s h V (x.res g))
    (q p : ℕ) (e : q = p) (he : -(p : ℤ) = -(q : ℤ)) (s : ℤ) (h : -(p : ℤ) + n = s) (hq : -(q : ℤ) + n = s) :
    (chainsXIso R E p).inv ≫ (((chains R).obj E).XIsoOfEq he).hom ≫ (chainsXIso R E q).hom ≫ awexPhi a ha q s hq =
      awexPhi a ha p s h := by sorry
