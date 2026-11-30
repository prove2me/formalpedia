-- Prove2me | Theorems.hex_31.hex_5c.Thm_GlobalTheory_AdaptedCover_exists_adaptedPolydisc_centred
-- name    : GlobalTheory.AdaptedCover.exists_adaptedPolydisc_centred
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:24:45.938042+00:00
-- url     : https://prove2.me/theorems/315c4322-0a4d-57a1-8279-b0a3cffcc8ea
-- title:
--   Adapted Cover: exists adapted Polydisc centred
-- statement:
--   The Adapted Cover construction uses the exists adapted Polydisc centred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPolydiscExistsAt.lean#L139-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPolydiscExistsAt.lean#L139-L153

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.AdaptedCover
noncomputable section

theorem GlobalTheory.AdaptedCover.exists_adaptedPolydisc_centred :
    ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X)
      (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsBoundary A L s D → ∀ x : X,
      ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)),
        IsAdaptedPolydisc A D ψ σ ∧ x ∈ ψ.source ∧ ψ x = 0 := by sorry
