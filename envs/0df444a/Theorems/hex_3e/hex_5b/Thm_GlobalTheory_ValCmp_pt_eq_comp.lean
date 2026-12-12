-- Prove2me | Theorems.hex_3e.hex_5b.Thm_GlobalTheory_ValCmp_pt_eq_comp
-- name    : GlobalTheory.ValCmp.pt_eq_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:37:32.244565+00:00
-- url     : https://prove2.me/theorems/3e5bb2cb-b8cc-5ad8-9a74-db4772d08535
-- title:
--   Val Cmp: pt eq comp
-- statement:
--   The Val Cmp construction uses the pt eq comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDivisorOfForallCompleteDvrPoints.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDivisorOfForallCompleteDvrPoints.lean#L20-L26

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInAllCompleteDVRNormalNoetherianStatement
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCdvrDominating
import Definitions.hex_d8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDivisorOfForallCompleteDvrPoints
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
noncomputable section
open GlobalTheory GlobalTheory.ValCmp
variable {k Ω : Type} [CommRing k] [Field Ω] [Algebra k Ω]

theorem GlobalTheory.ValCmp.pt_eq_comp (M : RatModel k Ω) (z : M.Z) :
    M.pt = spMap (M.O z).val.toRingHom ≫ (spMap (M.stalkEquiv z).toRingHom ≫ M.Z.fromSpecStalk z) := by sorry
