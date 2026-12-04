-- Prove2me | solution 1 for GlobalTheory.SmoothCyclic.integrable_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:01:50.650639+00:00
-- url     : https://prove2.me/submissions/60085e20-293f-4653-b7d9-e0fec3d36d0a

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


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
namespace GlobalTheory.SmoothCyclic
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {v : Formalism.REAL.UJ ε → E} (hv : Continuous v) :
    Integrable (fun g : Formalism.REAL.UJ ε => φ (umat g) • v g) (Formalism.REAL.muG ε) := by
  obtain ⟨hemb, -⟩ := Formalism.REAL.isClosedEmbeddingMatrix n ε
  have hψc : HasCompactSupport fun g : Formalism.REAL.UJ ε => φ (umat g) := hφc.comp_isClosedEmbedding hemb
  exact ((hφ.comp hemb.continuous).smul hv).integrable_of_hasCompactSupport hψc.smul_right
end GlobalTheory.SmoothCyclic
