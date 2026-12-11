-- Prove2me | Theorems.hex_14.hex_29.Thm_GlobalTheory_TauLocal_exists_chart_all
-- name    : GlobalTheory.TauLocal.exists_chart_all
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T05:08:03.479397+00:00
-- url     : https://prove2.me/theorems/1429d862-dd1b-57f1-8efa-ed59be1006a1
-- title:
--   Tau Local: exists chart all
-- statement:
--   The Tau Local construction uses the exists chart all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L257-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTauLattice.lean#L257-L263

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {R : Type} [CommRing R] [IsLocalRing R] {B : Over (Sp R)} [GrpObj B] [IsCommMonObj B]

theorem GlobalTheory.TauLocal.exists_chart_all (M : RigLB B) :
    ∃ jj : ((𝟙_ (Over (Sp R))).left ⟶ B.left) → M.L.ι, ∀ ψ y, ψ y ∈ M.L.U (jj ψ) := by sorry
