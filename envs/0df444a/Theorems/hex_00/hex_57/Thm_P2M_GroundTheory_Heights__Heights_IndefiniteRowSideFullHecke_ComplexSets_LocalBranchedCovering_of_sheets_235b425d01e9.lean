-- Prove2me | Theorems.hex_00.hex_57.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LocalBranchedCovering_of_sheets_235b425d01e9
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LocalBranchedCovering_of_sheets_235b425d01e9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:42.731773+00:00
-- url     : https://prove2.me/theorems/0057ca1f-dab9-5859-81c8-2ef20c925741
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets Local Branched Covering of sheets 235b425d01e9: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Compl
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets Local Branched Covering of sheets 235b425d01e9 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets Local Branched Covering of sheets 235b425d01e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLocalBranchedCovering.lean#L24-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLocalBranchedCovering.lean#L24-L173

import Mathlib
import Definitions.hex_ea.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLocalBranchedCovering
import Definitions.hex_a1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDiscriminantSheetCover
import Definitions.hex_02.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedFibreOpen
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_0b.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchOffHypersurface
import Definitions.hex_e3.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PManifoldZerosComplementConnected
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_BasicOpenSteps
import Definitions.hex_0a.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLocalBranchedCovering
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial Topology Matrix
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.LocalBranchedCovering

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LocalBranchedCovering_of_sheets_235b425d01e9 {σ : Type} [Fintype σ] {k : ℕ} (Z : Set (σ → ℂ)) (hZ : IsClosed Z)
    (A : (σ → ℂ) →L[ℂ] (Fin k → ℂ)) (P : MvPolynomial (Fin k) ℂ) (hP : P ≠ 0)
    (hfin : ∀ y, {z | z ∈ Z ∧ A z = y}.Finite)
    (hsheet : ∀ y, eval y P ≠ 0 → ∃ (O : Set (Fin k → ℂ)) (N : ℕ) (s : Fin N → (Fin k → ℂ) → σ → ℂ),
      IsOpen O ∧ y ∈ O ∧ (∀ j, DifferentiableOn ℂ (s j) O) ∧
      ∀ y' ∈ O, (∀ j, s j y' ∈ Z ∧ A (s j y') = y') ∧ Function.Injective (fun j => s j y') ∧
        ∀ z ∈ Z, A z = y' → z ∈ Set.range (fun j => s j y'))
    (hopen : ∀ z ∈ Z, (∃ N ∈ 𝓝 z, ∀ z' ∈ N, z' ∈ Z → A z' = A z → z' = z) →
      ∀ W' ∈ 𝓝 z, A '' (Z ∩ W') ∈ 𝓝 (A z))
    (w : σ → ℂ) (U : Set (σ → ℂ)) (hU : U ∈ 𝓝 w) :
    ∃ (W : Set (σ → ℂ)) (D : Set (Fin k → ℂ)) (m : ℕ) (δ : (Fin k → ℂ) → ℂ),
      IsOpen W ∧ w ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧ IsOpen D ∧ A w ∈ D ∧
      (∀ z ∈ Z ∩ W, A z = A w → z = w) ∧
      (∀ z ∈ Z ∩ closure W, A z ∈ D → z ∈ W) ∧
      DifferentiableOn ℂ δ D ∧
      (∀ V : Set (Fin k → ℂ), IsOpen V → V ⊆ D → V.Nonempty → ∃ t ∈ V, δ t ≠ 0) ∧
      (∀ y ∈ D, δ y ≠ 0 → ∃ (O : Set (Fin k → ℂ)) (s : Fin m → (Fin k → ℂ) → σ → ℂ),
        IsOpen O ∧ y ∈ O ∧ (∀ j, DifferentiableOn ℂ (s j) O) ∧
        ∀ y' ∈ O, (∀ j, s j y' ∈ Z ∩ W ∧ A (s j y') = y') ∧
          Function.Injective (fun j => s j y') ∧
          ∀ z ∈ Z ∩ W, A z = y' → z ∈ Set.range (fun j => s j y')) ∧
      ∀ z ∈ Z ∩ W, ∀ ε > 0, A '' (Z ∩ Metric.ball z ε) ∈ 𝓝 (A z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«ComplexSets».«LocalBranchedCovering».«of_sheets» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LocalBranchedCovering_of_sheets_235b425d01e9
