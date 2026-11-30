-- Prove2me | Theorems.hex_31.hex_97.Thm_GlobalTheory_PoincareLocal_rTot_comparable_tSum
-- name    : GlobalTheory.PoincareLocal.rTot_comparable_tSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:06:19.523937+00:00
-- url     : https://prove2.me/theorems/3197c0c8-cb32-45fd-aa7a-d61d95f113c5
-- title:
--   Poincare Local: r Tot comparable t Sum
-- statement:
--   The Poincare Local construction uses the r Tot comparable t Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialComparableTsum.lean#L36-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialComparableTsum.lean#L36-L140

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_43.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialComparableTsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.PoincareLocal

theorem GlobalTheory.PoincareLocal.rTot_comparable_tSum : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)),
    IsBoundary A L s D → IsAdaptedPolydisc A D ψ σ → ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ Metric.ball (0 : Fin e → ℂ) (1 / 2), ψ.symm z ∉ ⋃ i, D i →
        C⁻¹ * tSum σ z ≤ rTot L s (ψ.symm z) ∧ rTot L s (ψ.symm z) ≤ C * tSum σ z := by sorry
