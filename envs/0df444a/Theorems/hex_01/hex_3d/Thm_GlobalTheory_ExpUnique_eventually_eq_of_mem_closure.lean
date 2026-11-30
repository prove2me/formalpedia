-- Prove2me | Theorems.hex_01.hex_3d.Thm_GlobalTheory_ExpUnique_eventually_eq_of_mem_closure
-- name    : GlobalTheory.ExpUnique.eventually_eq_of_mem_closure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:39:08.996826+00:00
-- url     : https://prove2.me/theorems/013d3196-b1a7-5b08-ba79-297e05b4d53b
-- title:
--   Exp Unique: eventually eq of mem closure
-- statement:
--   The Exp Unique construction uses the eventually eq of mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExpEqOfPeriodsOfMarking.lean#L141-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExpEqOfPeriodsOfMarking.lean#L141-L160

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueRealLinearOfEventuallyAddModDiscrete
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExpEqOfPeriodsOfMarking
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.ExpUnique
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct

theorem GlobalTheory.ExpUnique.eventually_eq_of_mem_closure {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {X : Scheme.{0}}
    {e e' : V → (Sp ℂ ⟶ X)} (he : IsHolTo Set.univ e) (he' : IsHolTo Set.univ e') (h0 : e' 0 = e 0) :
    ∀ᶠ p : V × V in 𝓝 0, p ∈ closure {p : V × V | e' p.1 = e p.2} → e' p.1 = e p.2 := by sorry
