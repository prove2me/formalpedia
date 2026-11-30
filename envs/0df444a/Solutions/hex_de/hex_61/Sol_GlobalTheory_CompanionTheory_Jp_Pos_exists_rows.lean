-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.exists_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:07.40151+00:00
-- url     : https://prove2.me/submissions/6b8c5fab-69af-4d87-b804-72e5a71112b9

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution (β : Matrix (Fin n) (Fin n) k) (a : ℕ) (h : β.rank ≤ a) :
    ∃ c : Fin a → Fin n → k, ∀ Y : Matrix (Fin n) (Fin n) k, (∀ i, c i ᵥ* Y = 0) → Matrix.trace (Y * β) = 0 := by
  obtain ⟨f, -, hf, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range β.row)
  have hd : Module.finrank k (Submodule.span k (Set.range β.row)) ≤ a := by
    rw [← Matrix.rank_eq_finrank_span_row]; exact h
  refine ⟨fun i => if h' : i.1 < Module.finrank k (Submodule.span k (Set.range β.row)) then f ⟨i.1, h'⟩ else 0,
    fun Y hY => ?_⟩
  have hle : Submodule.span k (Set.range f) ≤ LinearMap.ker Y.vecMulLinear := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := hY ⟨i.1, i.2.trans_le hd⟩
    simpa [LinearMap.mem_ker] using this
  have hrow : ∀ j, β j ᵥ* Y = 0 := by
    intro j
    have h1 : β j ∈ Submodule.span k (Set.range f) := by
      rw [hf]; exact Submodule.subset_span ⟨j, rfl⟩
    simpa [LinearMap.mem_ker] using hle h1
  rw [Matrix.trace_mul_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [Matrix.diag, Matrix.mul_apply_eq_vecMul, hrow j]
end GlobalTheory.CompanionTheory.Jp.Pos
