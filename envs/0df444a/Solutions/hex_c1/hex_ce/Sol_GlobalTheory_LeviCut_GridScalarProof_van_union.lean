-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.van_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:37.275864+00:00
-- url     : https://prove2.me/submissions/18e0fb42-602a-4191-8154-3735d06c11ee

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
    {i s : ℕ} (hs1 : a ≤ s) (hs2 : s ≤ a + b) {U : Module.End ℚ V} (hU : U ∈ vanSub (a + b) e lam (Finset.Ico i a)) :
    U ∈ vanSub (a + b) e lam (Finset.Ico i a ∪ Finset.Ico s (a + b)) := by
  intro μ x hx hlt
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨h1, h2⟩ := hD μ x hx hx0
  have hs := h1 s hs2
  have hdisj : Disjoint (Finset.Ico i a) (Finset.Ico s (a + b)) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_Ico] at hy1 hy2; omega
  rw [Finset.sum_union hdisj, Finset.sum_union hdisj] at hlt
  rw [← Finset.sum_range_add_sum_Ico _ hs2, ← Finset.sum_range_add_sum_Ico _ hs2] at h2
  apply hU μ x hx
  linarith
end GlobalTheory.LeviCut.GridScalarProof
