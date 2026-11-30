-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.entry_le_of_lg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:19.876242+00:00
-- url     : https://prove2.me/submissions/e0627cb4-b60a-40a7-aec8-463daf2fb777

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_nonneg
import Theorems.hex_01.hex_c5.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_eq
import Theorems.hex_6b.hex_5c.Thm_GlobalTheory_CompanionTheory_LengthGL_phi_pos
import Theorems.hex_b7.hex_20.Thm_GlobalTheory_CompanionTheory_LengthGL_sq_entry_le_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LengthGL
theorem _root_.solution {R : ℝ} {y : Mat n} (hy : lg y ≤ R) :
    (∀ a b, ‖y a b‖ ≤ Real.exp R) ∧ ∀ a b, ‖y⁻¹ a b‖ ≤ Real.exp R := by
  rw [lg_eq, Real.log_le_iff_le_exp (phi_pos y)] at hy
  have h1 := hs_nonneg y
  have h2 := hs_nonneg y⁻¹
  have key : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ Real.exp R → 1 ≤ Real.exp R → t ≤ Real.exp R := by
    intro t ht h h'
    by_contra hc
    push_neg at hc
    nlinarith
  have hE : 1 ≤ Real.exp R := by linarith
  exact ⟨fun a b => key _ (norm_nonneg _) ((sq_entry_le_hs y a b).trans (by linarith)) hE,
    fun a b => key _ (norm_nonneg _) ((sq_entry_le_hs y⁻¹ a b).trans (by linarith)) hE⟩
end GlobalTheory.CompanionTheory.LengthGL
