-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.van_Ico_of_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:30.333715+00:00
-- url     : https://prove2.me/submissions/952e86e6-4ccc-46ca-8a38-3fb44ce38bf6

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {a b : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} (hD : Dom (a + b) e lam)
    {T : Module.End ℚ V} (hT : T ∈ vanSub (a + b) e lam (Finset.range a)) {i : ℕ} (hi : i ≤ a) :
    T ∈ vanSub (a + b) e lam (Finset.Ico i a) := by
  intro μ x hx hlt
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨h1, -⟩ := hD μ x hx hx0
  have hi' := h1 i (by omega)
  apply hT μ x hx
  rw [← Finset.sum_range_add_sum_Ico _ hi, ← Finset.sum_range_add_sum_Ico _ hi]
  linarith
end GlobalTheory.LeviCut.GridScalarProof
