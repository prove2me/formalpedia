-- Prove2me | Theorems.hex_05.hex_74.Thm_GlobalTheory_PeriodFamily_span_range_eq_top_of_liftSemi
-- name    : GlobalTheory.PeriodFamily.span_range_eq_top_of_liftSemi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:57:53.563818+00:00
-- url     : https://prove2.me/theorems/05740475-5de1-5ee4-bb4d-c205366b00f5
-- title:
--   Period Family: span range eq top of lift Semi
-- statement:
--   The Period Family construction uses the span range eq top of lift Semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeEqTopOfLiftSemi.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeEqTopOfLiftSemi.lean#L15-L23

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_39.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeformationComplexStatement
import Definitions.hex_a3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeEqTopOfLiftSemi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PeriodFamily

theorem GlobalTheory.PeriodFamily.span_range_eq_top_of_liftSemi {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] (f : M →ₛₗ[algebraMap R R'] M')
    (h : Function.Surjective (liftSemi f)) : Submodule.span R' (Set.range f) = ⊤ := by sorry
