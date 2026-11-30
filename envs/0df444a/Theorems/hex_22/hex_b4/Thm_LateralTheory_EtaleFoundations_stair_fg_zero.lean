-- Prove2me | Theorems.hex_22.hex_b4.Thm_LateralTheory_EtaleFoundations_stair_fg_zero
-- name    : LateralTheory.EtaleFoundations.stair_fg_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:37.734649+00:00
-- url     : https://prove2.me/theorems/22b4cd05-ba41-5b3a-9be3-3699d23975af
-- title:
--   Etale Foundations: stair fg zero
-- statement:
--   The Etale Foundations construction uses the stair fg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCyclesLocallyLiftOfRowExactAndDescent.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCyclesLocallyLiftOfRowExactAndDescent.lean#L38-L42

import Definitions.hex_04.hex_cf.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexLocallyExactOfLiftedSections
import Definitions.hex_85.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCyclesLocallyLiftOfRowExactAndDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.stair_fg_zero {R : Type} [CommRing R] (T : Cx R) (w : ℤ) {V : Scheme.{0}} (z : Sec (T.sc w).X₁ V) :
    Sec.map (T.sc w).g (Sec.map (T.sc w).f z) = 0 := by sorry
