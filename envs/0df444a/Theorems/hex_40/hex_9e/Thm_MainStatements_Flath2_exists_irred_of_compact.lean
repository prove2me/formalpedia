-- Prove2me | Theorems.hex_40.hex_9e.Thm_MainStatements_Flath2_exists_irred_of_compact
-- name    : MainStatements.Flath2.exists_irred_of_compact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:13:59.228934+00:00
-- url     : https://prove2.me/theorems/409e74fd-c444-537f-a0c0-a70fffc6d945
-- title:
--   Flath2: exists irred of compact
-- statement:
--   The Flath2 construction uses the exists irred of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/ExistsIrreducibleSubrepresentationBis.lean#L80-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/ExistsIrreducibleSubrepresentationBis.lean#L80-L132

import Mathlib
import Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
import Definitions.hex_c8.hex_b2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_ExistsIrreducibleSubrepresentationBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
noncomputable section
open MainStatements MainStatements.Flath2
variable {G : Type} [Group G] [TopologicalSpace G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ρ : G →* (H →L[ℂ] H)}

theorem MainStatements.Flath2.exists_irred_of_compact (hρ : IsUnitaryRep ρ) {W : Submodule ℂ H} (hW : IsSubrep ρ W)
    [W.HasOrthogonalProjection] (A : H →L[ℂ] H) (hA : IsCompactOperator A) (hA0 : A ≠ 0)
    (hAW : ∀ x, A (W.starProjection x) = A x)
    (hAY : ∀ (Y : Submodule ℂ H) [Y.HasOrthogonalProjection], IsSubrep ρ Y → Y ≤ W →
      ∀ x, A (Y.starProjection x) = Y.starProjection (A x)) :
    ∃ X ≤ W, IsIrredSubrep ρ X := by sorry
