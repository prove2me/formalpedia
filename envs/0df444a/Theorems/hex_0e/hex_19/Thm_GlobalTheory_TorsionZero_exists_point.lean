-- Prove2me | Theorems.hex_0e.hex_19.Thm_GlobalTheory_TorsionZero_exists_point
-- name    : GlobalTheory.TorsionZero.exists_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:49:46.428861+00:00
-- url     : https://prove2.me/theorems/0e192e0e-60ba-4598-80cc-8830a35db4da
-- title:
--   Torsion Zero: exists point
-- statement:
--   The Torsion Zero construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L128-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L128-L138

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
variable {K : Type} [Field K] {X : Scheme.{0}}

theorem GlobalTheory.TorsionZero.exists_point (p : X ⟶ Sp K) {U : X.Opens} (hU : IsAffineOpen U) (e : Γ(X, U) →+* K)
    (he : ∀ a, e (constFn p U a) = a) :
    ∃ z : Sp K ⟶ X, z ≫ p = 𝟙 _ ∧ ∃ h : ⊤ ≤ z ⁻¹ᵁ U, ∀ f, val z U h f = e f := by sorry
