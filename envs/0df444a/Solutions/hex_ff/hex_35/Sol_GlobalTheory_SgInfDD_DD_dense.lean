-- Prove2me | solution 1 for GlobalTheory.SgInfDD.DD_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:21.139901+00:00
-- url     : https://prove2.me/submissions/6458d5f0-3373-416a-b227-b01d44cf6b5d

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_SgInfDD_DD_stable
import Theorems.hex_29.hex_89.Thm_GlobalTheory_SgInfDD_mem_DD_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SgInfDD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)}
namespace GlobalTheory.SgInfDD
theorem _root_.solution (hσ : IsURepOn (GG k r) σ) (hirr : IsIrredOn (GG k r) σ) {w : H} (hw : w ≠ 0) :
    Dense (DD σ w : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hst : ∀ g ∈ GG k r, ∀ v ∈ (DD σ w).topologicalClosure, σ g v ∈ (DD σ w).topologicalClosure := by
    intro g hg v hv
    have hle : (DD σ w).topologicalClosure ≤ ((DD σ w).topologicalClosure).comap (σ g : H →ₗ[ℂ] H) := by
      refine Submodule.topologicalClosure_minimal _ ?_ ?_
      · exact (DD_stable hσ w hg).trans (Submodule.comap_mono (DD σ w).le_topologicalClosure)
      · exact (DD σ w).isClosed_topologicalClosure.preimage (σ g).continuous
    exact hle hv
  rcases hirr (DD σ w).topologicalClosure (DD σ w).isClosed_topologicalClosure hst with h | h
  · exfalso
    have h1 : w ∈ (DD σ w).topologicalClosure := (DD σ w).le_topologicalClosure (mem_DD_self hσ w)
    rw [h, Submodule.mem_bot] at h1
    exact hw h1
  · exact h
end GlobalTheory.SgInfDD
