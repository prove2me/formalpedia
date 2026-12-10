-- Prove2me | Theorems.hex_1c.hex_0a.Thm_GlobalTheory_PtExt_exists_sub_tower
-- name    : GlobalTheory.PtExt.exists_sub_tower
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:05:16.839206+00:00
-- url     : https://prove2.me/theorems/1c0a85c5-39c8-5177-afed-ed8870f0b257
-- title:
--   Pt Ext: exists sub tower
-- statement:
--   The Pt Ext construction uses the exists sub tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPrimitiveDeRhamTorsionTowerPresentation.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPrimitiveDeRhamTorsionTowerPresentation.lean#L15-L20

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveStructureOfPrimitiveDeRhamClassStatement
import Definitions.hex_67.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPrimitiveDeRhamTorsionTowerPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt

theorem GlobalTheory.PtExt.exists_sub_tower {B : ℕ → Type} [∀ n, AddCommGroup (B n)] (r : ∀ n, B (n + 1) → B n)
    (hr : ∀ n, Function.Surjective (r n)) (a : ∀ n, B n) :
    ∃ h : ∀ n, B n, ∀ n, a n = h n - r n (h (n + 1)) := by sorry
