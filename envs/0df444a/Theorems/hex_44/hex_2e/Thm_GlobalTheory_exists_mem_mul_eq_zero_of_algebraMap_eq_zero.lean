-- Prove2me | Theorems.hex_44.hex_2e.Thm_GlobalTheory_exists_mem_mul_eq_zero_of_algebraMap_eq_zero
-- name    : GlobalTheory.exists_mem_mul_eq_zero_of_algebraMap_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:33:15.071377+00:00
-- url     : https://prove2.me/theorems/442e73bb-db10-5ff4-ab7c-3c9f5927735e
-- title:
--   Global Theory: exists mem mul eq zero of algebra Map eq zero
-- statement:
--   The Global Theory construction uses the exists mem mul eq zero of algebra Map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineOpenNormalNoetherianCharZero.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineOpenNormalNoetherianCharZero.lean#L14-L35

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_86.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueProjectiveSpaceMapsOfAgreeGeometricPointsStatement
import Definitions.hex_dd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineOpenNormalNoetherianCharZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.exists_mem_mul_eq_zero_of_algebraMap_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] (M : Submonoid R) [IsLocalization M S] :
    ∃ f ∈ M, ∀ a : R, algebraMap R S a = 0 → f * a = 0 := by sorry
