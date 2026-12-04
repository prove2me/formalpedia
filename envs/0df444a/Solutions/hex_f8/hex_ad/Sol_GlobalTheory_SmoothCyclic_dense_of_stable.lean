-- Prove2me | solution 1 for GlobalTheory.SmoothCyclic.dense_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:23:49.794571+00:00
-- url     : https://prove2.me/submissions/f0c0b2b4-3b72-4c8f-8063-4f8839260c34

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
namespace GlobalTheory.SmoothCyclic
theorem _root_.solution (hirr : IsIrredOn (UJset ε) σ) {S : Submodule ℂ H} (hS : ∀ g ∈ UJset ε, ∀ v ∈ S, σ g v ∈ S)
    (h0 : S ≠ ⊥) : Dense (S : Set H) := by
  rcases hirr S.topologicalClosure S.isClosed_topologicalClosure
    (fun g hg v hv => map_mem_closure (σ g).continuous hv (hS g hg)) with h | h
  · exact absurd (eq_bot_iff.2 (h ▸ S.le_topologicalClosure)) h0
  · exact Submodule.dense_iff_topologicalClosure_eq_top.2 h
end GlobalTheory.SmoothCyclic
