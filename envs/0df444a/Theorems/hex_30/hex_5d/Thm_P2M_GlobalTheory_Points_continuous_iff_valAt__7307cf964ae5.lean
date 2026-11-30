-- Prove2me | Theorems.hex_30.hex_5d.Thm_P2M_GlobalTheory_Points_continuous_iff_valAt__7307cf964ae5
-- name    : P2M_GlobalTheory_Points_continuous_iff_valAt__7307cf964ae5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:56.581888+00:00
-- url     : https://prove2.me/theorems/305dc50a-2f7b-5a6f-8451-f75f47e423ec
-- title:
--   P2 M Global Theory Points continuous iff val At  7307cf964ae5: P2 M Global Theory Points continuous iff val At  7307cf964ae5
-- statement:
--   The P2 M Global Theory Points continuous iff val At  7307cf964ae5 construction uses the P2 M Global Theory Points continuous iff val At  7307cf964ae5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L904-L907
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L904-L907

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm.R
variable {X : Scheme.{0}}

theorem P2M_GlobalTheory_Points_continuous_iff_valAt__7307cf964ae5 {B : Type*} [TopologicalSpace B] {e : B → (Sp ℂ ⟶ X)} :
    Continuous e ↔ ∀ U : X.Opens, IsOpen {b | ⊤ ≤ e b ⁻¹ᵁ U} ∧
      ∀ f : Γ(X, U), ContinuousOn (fun b => valAt' (e b) U f) {b | ⊤ ≤ e b ⁻¹ᵁ U} := by sorry

alias «GlobalTheory».«Points».«continuous_iff_valAt'» := P2M_GlobalTheory_Points_continuous_iff_valAt__7307cf964ae5
