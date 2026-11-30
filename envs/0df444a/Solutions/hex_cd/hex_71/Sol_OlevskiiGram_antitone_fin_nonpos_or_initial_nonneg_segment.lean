-- Prove2me | solution 1 for OlevskiiGram.antitone_fin_nonpos_or_initial_nonneg_segment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:53:03.647438+00:00
-- url     : https://prove2.me/submissions/36aa8e7a-cd42-4619-9692-6f69de7661d0

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N : ℕ} (lam : Fin N → ℝ) (hanti : Antitone lam) :
    (∀ i : Fin N, lam i ≤ 0) ∨
      ∃ m : ℕ, ∃ hN : m + 1 ≤ N,
        (∀ r : Fin (m + 1), 0 ≤ lam (Fin.castLE hN r)) ∧
        (∀ i : Fin N, m + 1 ≤ (i : ℕ) → lam i ≤ 0) := by
  classical
  by_cases hall : ∀ i : Fin N, lam i ≤ 0
  · exact Or.inl hall
  · right
    have hExistsNot : ∃ i : Fin N, ¬ lam i ≤ 0 := not_forall.mp hall
    rcases hExistsNot with ⟨i0, hi0⟩
    have hi0nonneg : 0 ≤ lam i0 := le_of_lt (lt_of_not_ge hi0)
    let S : Finset (Fin N) := Finset.univ.filter fun i => 0 ≤ lam i
    have hSnonempty : S.Nonempty := by
      refine ⟨i0, ?_⟩
      simp [S, hi0nonneg]
    rcases Finset.exists_max_image S (fun i : Fin N => (i : ℕ)) hSnonempty with
      ⟨imax, himax_mem, himax_max⟩
    let m : ℕ := imax
    have hmN : m + 1 ≤ N := Nat.succ_le_of_lt imax.isLt
    refine ⟨m, hmN, ?_, ?_⟩
    · intro r
      have hrle : (Fin.castLE hmN r : Fin N) ≤ imax := by
        exact Nat.lt_succ_iff.mp r.isLt
      have himax_nonneg : 0 ≤ lam imax := by
        have := (Finset.mem_filter.mp himax_mem).2
        simpa [S] using this
      exact himax_nonneg.trans (hanti hrle)
    · intro i hi
      by_contra hnot
      have hinonneg : 0 ≤ lam i := le_of_lt (lt_of_not_ge hnot)
      have hi_mem : i ∈ S := by
        simp [S, hinonneg]
      have hile : (i : ℕ) ≤ m := himax_max i hi_mem
      omega
end OlevskiiGram
