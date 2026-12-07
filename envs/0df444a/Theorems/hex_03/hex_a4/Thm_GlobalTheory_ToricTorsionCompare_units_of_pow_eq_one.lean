-- Prove2me | Theorems.hex_03.hex_a4.Thm_GlobalTheory_ToricTorsionCompare_units_of_pow_eq_one
-- name    : GlobalTheory.ToricTorsionCompare.units_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:31.831488+00:00
-- url     : https://prove2.me/theorems/03a4a600-2f04-57f0-9a62-e5dd96e65e29
-- title:
--   Toric Torsion Compare: units of pow eq one
-- statement:
--   The Toric Torsion Compare construction uses the units of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToricTorsionUniformisationEqRestrictCharacters.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToricTorsionUniformisationEqRestrictCharacters.lean#L19-L35

import Mathlib
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_7b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothCommGroupSchemeEqOfPowEqOfClosedPointStatement
import Definitions.hex_57.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsToricTorsionSectionsUniformisationStatement
import Definitions.hex_8f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionMapUniformisationGenericStatement
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionSectionEqPushedTraitPointLocalStatement
import Definitions.hex_74.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionSectionEqPulledTraitPointFieldStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionUniformisationEqRestrictCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ToricTorsionCompare

theorem GlobalTheory.ToricTorsionCompare.units_of_pow_eq_one : ∀ (K : Type) [Field K] (O : ValuationSubring K) (X : Type) [AddCommGroup X] (k : ℕ), 1 ≤ k →
    ∀ (τ : Multiplicative X →* Kˣ), τ ^ k = 1 → ∃ τO : Multiplicative X →* Oˣ, ∀ x, ((τO x : O) : K) = (τ x : K) := by sorry
