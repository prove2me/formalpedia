-- Prove2me | Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
-- name    : GlobalTheory.TorsionZero.top_le_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:42:52.454913+00:00
-- url     : https://prove2.me/theorems/405897cc-020d-4883-8bc9-ddd27d894a7a
-- title:
--   Torsion Zero: top le iff
-- statement:
--   The Torsion Zero construction uses the top le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L110-L114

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

theorem GlobalTheory.TorsionZero.top_le_iff (z : Sp K ⟶ X) (U : X.Opens) :
    ⊤ ≤ z ⁻¹ᵁ U ↔ z (default : PrimeSpectrum K) ∈ U := by sorry
