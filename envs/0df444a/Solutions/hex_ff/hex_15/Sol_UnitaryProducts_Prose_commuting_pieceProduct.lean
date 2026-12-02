-- Prove2me | solution 1 for UnitaryProducts.Prose.commuting_pieceProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:29:24.636154+00:00
-- url     : https://prove2.me/submissions/e16489ce-33e7-432b-9d3a-9cfd108248b6

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_1e.hex_25.Thm_UnitaryProducts_Prose_commuting_evol_mul
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (A : ℕ → 𝕄) (N : ℕ)
    (hc : ∀ j < N, ∀ k < N, Commute (A j) (A k)) :
    pieceProduct (fun _ ↦ 1) A N = evol (∑ j ∈ Finset.range N, A j) 1 := by
  induction N with
  | zero => simp [pieceProduct, evol]
  | succ N ih =>
    have hprev : ∀ j < N, ∀ k < N, Commute (A j) (A k) :=
      fun j hj k hk ↦ hc j (Nat.lt_succ_of_lt hj) k (Nat.lt_succ_of_lt hk)
    have hsum : Commute (A N) (∑ j ∈ Finset.range N, A j) :=
      Commute.sum_right _ _ _ fun j hj ↦ hc N (Nat.lt_succ_self N) j
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    rw [pieceProduct, ih hprev, commuting_evol_mul hsum, one_smul, one_smul,
      Finset.sum_range_succ, add_comm]
end UnitaryProducts.Prose
