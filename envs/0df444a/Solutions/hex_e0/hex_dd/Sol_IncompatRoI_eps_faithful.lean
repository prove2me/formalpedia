-- Prove2me | solution 1 for IncompatRoI.eps_faithful
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T09:20:15.261927+00:00
-- url     : https://prove2.me/submissions/f903f353-e156-4873-a9f9-7c17ced135d7

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder
open IncompatRoI

/-! Solution to `IncompatRoI.eps_faithful` (arXiv:2605.11924v3, Section 5). `povmError E G` is a
sum of operator norms, each `≥ 0`; it is `0` iff every term is `0`, and the operator norm of
`Matrix.toEuclideanCLM M` vanishes iff `M = 0` (`toEuclideanCLM` is an equivalence). The POVM
hypotheses are not needed. No reused code. -/

theorem solution {A X : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype X]
    (E G : X → Matrix A A ℂ) (_hE : IsPOVM E) (_hG : IsPOVM G) :
    povmError E G = 0 ↔ E = G := by
  have hnorm : ∀ M : Matrix A A ℂ, opNorm M = 0 ↔ M = 0 := by
    intro M
    rw [opNorm, norm_eq_zero, EmbeddingLike.map_eq_zero_iff]
  unfold povmError
  have hnn : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ opNorm (E x - G x) :=
    fun x _ => norm_nonneg _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  simp only [Finset.mem_univ, true_implies, hnorm, sub_eq_zero]
  exact ⟨funext, fun h x => congrFun h x⟩
