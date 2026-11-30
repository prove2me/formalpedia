-- Prove2me | Theorems.hex_19.hex_d0.Thm_GroundTheory_Global_isElliptic_map_valuationSubringAtPrime
-- name    : GroundTheory.Global.isElliptic_map_valuationSubringAtPrime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:34.770575+00:00
-- url     : https://prove2.me/theorems/19d0714c-87d4-5448-b5bf-90df153e869d
-- title:
--   Global: is Elliptic map valuation Subring At Prime
-- statement:
--   The Global construction uses the is Elliptic map valuation Subring At Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L180-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L180-L186

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type*} [Field F] [Algebra R F]
  [IsFractionRing R F] (v : HeightOneSpectrum R)

theorem GroundTheory.Global.isElliptic_map_valuationSubringAtPrime (W : WeierstrassCurve R) (hΔ : W.Δ ∉ v.asIdeal) :
    (W.map (algebraMap R (v.valuationSubringAtPrime F))).IsElliptic := by sorry
