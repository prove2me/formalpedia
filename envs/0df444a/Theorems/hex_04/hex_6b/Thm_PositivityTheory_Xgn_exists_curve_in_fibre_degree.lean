-- Prove2me | Theorems.hex_04.hex_6b.Thm_PositivityTheory_Xgn_exists_curve_in_fibre_degree
-- name    : PositivityTheory.Xgn.exists_curve_in_fibre_degree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:05:02.681098+00:00
-- url     : https://prove2.me/theorems/046b7e78-7bbb-56a4-86df-b4162a8aeaa4
-- title:
--   Xgn: exists curve in fibre degree
-- statement:
--   The Xgn construction uses the exists curve in fibre degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsCurveInFibreDegree.lean#L90-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsCurveInFibreDegree.lean#L90-L107

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_2e.hex_a2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsCurveInFibreDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem PositivityTheory.Xgn.exists_curve_in_fibre_degree : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (O : Type) [CommRing O] (s : X ⟶ Spec (CommRingCat.of O)) [IsSeparated s] [LocallyOfFiniteType s] (ϖ : Ω) (Γ : FibreCurve ξ ϖ), IsCptGen ξ → ∃ Y : Crv.CurveIn Γ.C Γ.η, Y.x = Γ.z ∧ ∀ (L : Lat ξ Ω) (n : ℤ), L.IsVB 1 ⊤ → (Γ.HasDeg L n ↔ Y.IsDeg L n) := by sorry
