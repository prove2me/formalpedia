-- Prove2me | Theorems.hex_06.hex_a6.Thm_GlobalTheory_UMin_PrimCmp_symTup_mul
-- name    : GlobalTheory.UMin.PrimCmp.symTup_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:37:50.265491+00:00
-- url     : https://prove2.me/theorems/06a638f1-20b3-5870-a08a-1d5144cecc69
-- title:
--   Prim Cmp: sym Tup mul
-- statement:
--   The Prim Cmp construction uses the sym Tup mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFamiliesThetaSymmetricMinMemberCompare.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFamiliesThetaSymmetricMinMemberCompare.lean#L41-L45

import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingElementarySymmetricUnit
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFamiliesThetaSymmetricMinMemberCompare
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.PrimCmp

theorem GlobalTheory.UMin.PrimCmp.symTup_mul {R : Type} [CommRing R] {N : ℕ} (c : Fin N → R) (t : R) (j : Fin N) :
    symTup (fun b => t * c b) j = t ^ N.factorial * symTup c j := by sorry
