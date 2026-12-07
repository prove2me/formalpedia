-- Prove2me | Theorems.hex_0f.hex_0e.Thm_P2M_GlobalTheory_InertiaTate_iterate_map_mul__4af3320efb4b
-- name    : P2M_GlobalTheory_InertiaTate_iterate_map_mul__4af3320efb4b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:02.992509+00:00
-- url     : https://prove2.me/theorems/0f0e041c-58e2-5fde-8041-613c358e547e
-- title:
--   P2 M Global Theory Inertia Tate iterate map mul  4af3320efb4b: P2 M Global Theory Inertia Tate iterate map mul  4af3320efb4b
-- statement:
--   The P2 M Global Theory Inertia Tate iterate map mul  4af3320efb4b construction uses the P2 M Global Theory Inertia Tate iterate map mul  4af3320efb4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExponentInertiaTateModuleFiniteResidue.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExponentInertiaTateModuleFiniteResidue.lean#L20-L25

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_d1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaPowFixesOfCommutativeStatement
import Definitions.hex_94.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosedStatement
import Definitions.hex_e2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfValues
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_c0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentInertiaTateModuleFiniteResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertiaTate

theorem P2M_GlobalTheory_InertiaTate_iterate_map_mul__4af3320efb4b {M : Type} [CommGroup M] (φ : M →* M) (j : ℕ) (a b : M) :
    (⇑φ)^[j] (a * b) = (⇑φ)^[j] a * (⇑φ)^[j] b := by sorry

alias «GlobalTheory».«InertiaTate».«iterate_map_mul'» := P2M_GlobalTheory_InertiaTate_iterate_map_mul__4af3320efb4b
