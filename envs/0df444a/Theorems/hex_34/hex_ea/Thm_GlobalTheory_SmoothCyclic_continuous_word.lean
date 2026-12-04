-- Prove2me | Theorems.hex_34.hex_ea.Thm_GlobalTheory_SmoothCyclic_continuous_word
-- name    : GlobalTheory.SmoothCyclic.continuous_word
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:22:53.648176+00:00
-- url     : https://prove2.me/theorems/34ea2e39-365b-5469-a48d-0a87d5ac7ab4
-- title:
--   Smooth Cyclic: continuous word
-- statement:
--   The Smooth Cyclic construction uses the continuous word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L268-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L268-L306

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

theorem GlobalTheory.SmoothCyclic.continuous_word [CompleteSpace H] [Nontrivial H] (hσ : IsURepOn (UJset ε) σ) (hirr : IsIrredOn (UJset ε) σ)
    {T : Type} [TopologicalSpace T] (fs : List (T → Matrix (Fin n) (Fin n) ℂ)) (hc : ∀ f ∈ fs, Continuous f)
    (hm : ∀ f ∈ fs, ∀ x, f x ∈ lieJ ε) :
    ∀ w ∈ smSub ε σ, Continuous fun x => (fs.map fun f => f x).foldr (dRep σ) w := by sorry
