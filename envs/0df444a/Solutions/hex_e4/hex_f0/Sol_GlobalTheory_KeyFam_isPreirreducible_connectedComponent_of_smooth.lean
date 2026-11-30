-- Prove2me | solution 1 for GlobalTheory.KeyFam.isPreirreducible_connectedComponent_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:34:27.456817+00:00
-- url     : https://prove2.me/submissions/d63483b8-8884-4396-bf56-32ed492b7226

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Theorems.hex_16.hex_bb.Thm_GlobalTheory_IsNormalScheme_connectedComponent_eq_irreducibleComponent
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.KeyFam
namespace GlobalTheory.KeyFam
theorem _root_.solution {K : Type} [Field K] {Z : Scheme.{0}}
    (g : Z ⟶ Spec (.of K)) [Smooth g] (z : Z) : IsPreirreducible (connectedComponent z) := by
  have hK : GlobalTheory.IsNormalScheme (Spec (.of K)) := inferInstance
  have : GlobalTheory.IsNormalScheme Z := (GlobalTheory.isNormalScheme_iff Z).mpr
    (forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth g ((GlobalTheory.isNormalScheme_iff _).mp hK))
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian g
  rw [GlobalTheory.IsNormalScheme.connectedComponent_eq_irreducibleComponent]
  exact isIrreducible_irreducibleComponent.2
end GlobalTheory.KeyFam
