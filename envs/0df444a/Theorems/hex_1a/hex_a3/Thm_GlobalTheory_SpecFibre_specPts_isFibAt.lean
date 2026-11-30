-- Prove2me | Theorems.hex_1a.hex_a3.Thm_GlobalTheory_SpecFibre_specPts_isFibAt
-- name    : GlobalTheory.SpecFibre.specPts_isFibAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:05:05.251177+00:00
-- url     : https://prove2.me/theorems/1aa34201-b663-57e8-8064-ded99cbaf84c
-- title:
--   Spec Fibre: spec Pts is Fib At
-- statement:
--   The Spec Fibre construction uses the spec Pts is Fib At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SpecPtsIsFibAt.lean#L18-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SpecPtsIsFibAt.lean#L18-L43

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_38.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicCurve
import Definitions.hex_05.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LePreimageOfUnit
import Definitions.hex_2b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SpecialisedPointsHolomorphicQuasiPeriodicStatement
import Definitions.hex_24.hex_45.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibresStatement
import Definitions.hex_27.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SpecPtsIsFibAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.SpecFibre

theorem GlobalTheory.SpecFibre.specPts_isFibAt : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (B : Type) [CommRing B] (bb : Base l B) (S : Scheme.{0}) [IsLocallyNoetherian S] (s : S ⟶ Sp B) (o : Obj D l bb s) (A : AnArc (𝓞 E)) (y : Sp ℂ⸨X⸩ ⟶ S) (Φ : GenPts A o.t y) (Γ : Germs) (Ψ : SpecPts Φ Γ), AnFin A → Φ.Rational → ∀ lin cst, IsFactor A lin cst → ∃ T' ≥ Ψ.T, IsHolTo {w : ℂ | T' < w.im} Ψ.yw ∧ ∀ w : ℂ, T' < w.im → IsFibAt A o.t lin cst w (Ψ.yw w) (Ψ.pi w) (Ψ.fr w) := by sorry
