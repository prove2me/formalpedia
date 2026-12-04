-- Prove2me | Theorems.hex_16.hex_36.Thm_GlobalTheory_SmoothCyclic_garding_mem
-- name    : GlobalTheory.SmoothCyclic.garding_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:42:56.504222+00:00
-- url     : https://prove2.me/theorems/16363b10-5960-56de-8652-4d3d9ba1881b
-- title:
--   Smooth Cyclic: garding mem
-- statement:
--   The Smooth Cyclic construction uses the garding mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L387-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L387-L389

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.SmoothCyclic
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {φ : Matrix (Fin n) (Fin n) ℂ → ℝ}

theorem GlobalTheory.SmoothCyclic.garding_mem [CompleteSpace H] (hσ : IsURepOn (UJset ε) σ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (w : H) : garding hσ hφ.continuous hφc w ∈ smSub ε σ := by sorry
