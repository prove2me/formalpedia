-- Prove2me | Theorems.hex_1a.hex_20.Thm_PositivityTheory_Xgn_ProperZeroNumerical_unit_change
-- name    : PositivityTheory.Xgn.ProperZeroNumerical.unit_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:47.936139+00:00
-- url     : https://prove2.me/theorems/1a20a1a9-752c-5692-913b-8bba10c5f4b7
-- title:
--   Proper Zero Numerical: unit change
-- statement:
--   The Proper Zero Numerical construction uses the unit change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/NormalProperLineOrder.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/NormalProperLineOrder.lean#L54-L57

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_c9.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecialFibreClosedSpecializationStatement
import Definitions.hex_bf.hex_86.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeZeroCurvePositive
import Definitions.hex_9a.hex_2c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_NormalProperLineOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ProperZeroNumerical
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem PositivityTheory.Xgn.ProperZeroNumerical.unit_change {L : Lat ξ Ω} {p : Cpt ξ} {σ π e f : Ω} {M : ℕ} (he : L.IsGenAt p e) (hf : L.IsGenAt p f)
    (h : unitAt ξ p (π / (σ / f) ^ M)) : unitAt ξ p (π / (σ / e) ^ M) := by sorry
