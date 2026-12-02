-- Prove2me | solution 1 for NestedLogitAssort.General.case3_bound
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T14:54:02.250738+00:00
-- url     : https://prove2.me/submissions/6f5cec9d-1151-46fe-b771-1858d8ae3f15

import Mathlib
import Definitions.hex_0b.hex_24.Def_NestedLogitAssort_General_T

open NestedLogitAssort NestedLogitAssort.General

/-- Total weight `V_i(S)` is nonnegative when `v_{i0}` and all `v_{ij}` are. -/
lemma V_nonneg {M : Type*} {n : ℕ} (I : Instance M n) (i : M) (S : Finset (Fin n))
    (hw0 : 0 ≤ I.w0 i) (hv : ∀ j, 0 ≤ I.v i j) :
    0 ≤ V I i S := by
  exact add_nonneg hw0 (Finset.sum_nonneg (fun j _ => hv j))

/-- `V_i(S)^{γ_i}` is nonnegative when `v_{i0}` and all `v_{ij}` are. -/
lemma Vpow_nonneg {M : Type*} {n : ℕ} (I : Instance M n) (i : M) (S : Finset (Fin n))
    (hw0 : 0 ≤ I.w0 i) (hv : ∀ j, 0 ≤ I.v i j) :
    0 ≤ V I i S ^ I.γ i := by
  exact Real.rpow_nonneg (V_nonneg I i S hw0 hv) (I.γ i)

namespace P2MHole01_c7e79468
universe u_1
theorem solution {M : Type u_1} {n : ℕ} (I : Instance M n) (i : M) (S : Finset (Fin n))
  (hw0 : (0 : ℝ) ≤ I.w0 i) (hv : ∀ (j : Fin n), (0 : ℝ) ≤ I.v i j) (hr : ∀ (j : Fin n), (0 : ℝ) ≤ I.r i j) :
  (0 : ℝ) ≤ R I i S := by
  have hnum : 0 ≤ ∑ j ∈ S, I.r i j * I.v i j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hr j) (hv j))
  exact div_nonneg hnum (V_nonneg I i S hw0 hv)
end P2MHole01_c7e79468

-- riskiest
/-- Expected revenue `R_i(S)` is nonnegative when the weights and revenues are.
`V_i(S) > 0` gives a quotient of two nonnegatives; `V_i(S) = 0` gives `a / 0 = 0`. -/
lemma R_nonneg {M : Type*} {n : ℕ} (I : Instance M n) (i : M) (S : Finset (Fin n))
    (hw0 : 0 ≤ I.w0 i) (hv : ∀ j, 0 ≤ I.v i j) (hr : ∀ j, 0 ≤ I.r i j) :
    0 ≤ R I i S := by
  (first | exact P2MHole01_c7e79468.solution I i S hw0 hv hr | (apply P2MHole01_c7e79468.solution <;> assumption))

/-- Algebraic core of the scaling step, over plain reals:
with `A ≥ 0`, `A·(R − b·x) = (b/2)·A·(R − 2·x) − (b/2 − 1)·A·R`. -/
lemma case3_identity (A Rr x b : ℝ) :
    A * (Rr - b * x) = b / 2 * (A * (Rr - 2 * x)) - (b / 2 - 1) * A * Rr := by
  ring

/-- **Case 3 of the proof of Theorem 11: `γ_i ≤ 1`, scaling from `2` to `β`.**
Davis, Gallego & Topaloglu, *Assortment Optimization under Variants of the Nested Logit Model*,
revised manuscript of June 18, 2013, proof of Theorem 11 (Appendix A.4), Case 3, pp. 48–49 (unnumbered): "Multiplying this
inequality by `β/2 ≥ 1`, we obtain `β ŷ_i ≥ V_i(S_i)^{γ_i}(β R_i(S_i)/2 − β x̂) ≥ V_i(S_i)^{γ_i}(R_i(S_i) − β x̂)`
for all `S_i ⊂ N`."

For a nest with `γ_i ≤ 1` and `b ≥ 2`, if `2 y_i ≥ V_i(S)^{γ_i}(R_i(S) − 2x)` for every `S ⊂ N`, then
`b y_i ≥ V_i(S)^{γ_i}(R_i(S) − b x)` for every `S ⊂ N`.

**Formalization Note.** On the page `b = β`, `x = x̂`, `y_i = ŷ_i`. Hypotheses: `v_{i0}, v_{ij} ≥ 0`,
`r_{ij} ≥ 0` (so that `R_i(S) ≥ 0`). -/
theorem solution {M : Type*} {n : ℕ} (I : Instance M n) (i : M)
    (hγ1 : I.γ i ≤ 1) (hw0 : 0 ≤ I.w0 i) (hv : ∀ j, 0 ≤ I.v i j) (hr : ∀ j, 0 ≤ I.r i j)
    (x yi b : ℝ) (hb : 2 ≤ b) (h2 : ∀ S : Finset (Fin n), T I i S (2 * x) ≤ 2 * yi) :
    ∀ S : Finset (Fin n), T I i S (b * x) ≤ b * yi := by
  intro S
  have hA : 0 ≤ V I i S ^ I.γ i := Vpow_nonneg I i S hw0 hv
  have hR : 0 ≤ R I i S := R_nonneg I i S hw0 hv hr
  have hhalf : 0 ≤ b / 2 := div_nonneg (zero_le_two.trans hb) (by norm_num)
  have hsub : 0 ≤ (b / 2 - 1) * (V I i S ^ I.γ i) * (R I i S) := by
    exact mul_nonneg (mul_nonneg (by linarith [hb]) hA) hR
  calc
    T I i S (b * x)
        = V I i S ^ I.γ i * (R I i S - b * x) := by rw [T]
    _ = b / 2 * T I i S (2 * x) - (b / 2 - 1) * (V I i S ^ I.γ i) * (R I i S) := by
        rw [T]
        exact case3_identity _ _ _ _
    _ ≤ b / 2 * T I i S (2 * x) := by
        linarith [hsub]
    _ ≤ b / 2 * (2 * yi) := mul_le_mul_of_nonneg_left (h2 S) hhalf
    _ = b * yi := by ring
