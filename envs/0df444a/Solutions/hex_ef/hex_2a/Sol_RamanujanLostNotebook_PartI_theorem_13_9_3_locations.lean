-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_13_9_3_locations
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:49.177393+00:00
-- url     : https://prove2.me/submissions/1db6aeb5-0527-48f3-822f-1adf5e8c4b1b

import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Theorems.hex_50.hex_97.Thm_RamanujanLostNotebook_PartI_entry_13_11_1_product
import Mathlib

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_9_3_complete`

Title: All partial-theta zeros are real and indexed.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.3, p. 304.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

noncomputable def c1393Cut (q : ℝ) (e : ℕ) : ℝ :=
  -(q ^ e)⁻¹

theorem c1393Cut_neg (q : ℝ) (hq : 0 < q) (e : ℕ) :
    c1393Cut q e < 0 := by
  unfold c1393Cut
  exact neg_neg_of_pos (inv_pos.mpr (pow_pos hq e))

theorem c1393Cut_anti (q : ℝ) (hq0 : 0 < q) (hq : q < 1) :
    StrictAnti (c1393Cut q) := by
  intro i j hij
  have h := (pow_right_strictAnti₀ hq0 hq) hij
  exact neg_lt_neg ((inv_lt_inv₀ (pow_pos hq0 i) (pow_pos hq0 j)).2 h)

theorem c1393Root_spec (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (i : ℕ) (hi : 0 < i) :
    ch13PLo q i < ch13PartialRoot q i ∧
      ch13PartialRoot q i < ch13PHi q i ∧
      ch13Partial (q : ℂ) (ch13PartialRoot q i : ℂ) = 0 := by
  have hn : ch13PartialRoot q i ≠ 0 :=
    ((entry_13_11_1_product q hq0 hq1 0).1 i hi).1
  let H : Prop := ∃ x : ℝ, ch13PLo q i < x ∧ x < ch13PHi q i ∧
    ch13Partial (q : ℂ) (x : ℂ) = 0
  have hH : H := by
    by_contra hh
    have hz : ch13PartialRoot q i = 0 := by
      unfold ch13PartialRoot ch13RootIn
      rw [dif_neg hh]
    exact hn hz
  unfold ch13PartialRoot ch13RootIn
  rw [dif_pos hH]
  exact Classical.choose_spec hH

theorem c1393Root_broad (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (j : ℕ) :
    ch13PartialRoot q (j + 1) ∈
      Set.Icc (c1393Cut q (2 * (j + 1))) (c1393Cut q (2 * j)) := by
  have hq : q < 1 := by linarith
  have hs := c1393Root_spec q hq0 hq1 (j + 1) (by omega)
  have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have h2 : 2 * (j + 1) - 2 = 2 * j := by omega
  by_cases hp : (j + 1) % 2 = 1
  · have hL : c1393Cut q (2 * (j + 1)) < ch13PartialRoot q (j + 1) := by
      simpa only [ch13PLo, if_pos hp, c1393Cut] using hs.1
    have hU : ch13PartialRoot q (j + 1) < c1393Cut q (2 * j + 1) := by
      simpa only [ch13PHi, if_pos hp, h1, c1393Cut] using hs.2.1
    exact ⟨hL.le, (hU.trans (c1393Cut_anti q hq0 hq (by omega))).le⟩
  · have hL : c1393Cut q (2 * j + 1) < ch13PartialRoot q (j + 1) := by
      simpa only [ch13PLo, if_neg hp, h1, c1393Cut] using hs.1
    have hU : ch13PartialRoot q (j + 1) < c1393Cut q (2 * j) := by
      simpa only [ch13PHi, if_neg hp, h2, c1393Cut] using hs.2.1
    exact ⟨((c1393Cut_anti q hq0 hq (by omega)).trans hL).le, hU.le⟩

theorem c1393Factor_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (a : ℂ) (j : ℕ) :
    ‖-(a / (ch13PartialRoot q (j + 1) : ℂ))‖ ≤ ‖a‖ * q ^ j := by
  have hq : q < 1 := by linarith
  let x := ch13PartialRoot q (j + 1)
  have hx := c1393Root_broad q hq0 hq1 j
  have hn : x < 0 :=
    hx.2.trans_lt (c1393Cut_neg q hq0 (2 * j))
  have hle : (q ^ (2 * j))⁻¹ ≤ -x := by
    have hh := hx.2
    unfold c1393Cut at hh
    dsimp only [x] at hn ⊢
    linarith
  have hi : (-x)⁻¹ ≤ q ^ (2 * j) := by
    simpa only [inv_inv] using
      inv_anti₀ (inv_pos.mpr (pow_pos hq0 (2 * j))) hle
  change ‖-(a / (x : ℂ))‖ ≤ ‖a‖ * q ^ j
  rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg hn, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (hi.trans (pow_le_pow_of_le_one hq0.le hq.le (by omega))) (norm_nonneg a)

theorem c1393Factor_summable (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (a : ℂ) :
    Summable (fun j : ℕ => ‖-(a / (ch13PartialRoot q (j + 1) : ℂ))‖) := by
  have hq : q < 1 := by linarith
  apply ((summable_geometric_of_lt_one hq0.le hq).mul_left ‖a‖).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact c1393Factor_bound q hq0 hq1 a j

private theorem c1393Factor_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (a : ℂ) (j : ℕ) :
    1 + a * (q : ℂ) ^ (2 * j + 1) * (1 + ch13Correction q (j + 1)) =
      1 - a / (ch13PartialRoot q (j + 1) : ℂ) := by
  have hn : ch13PartialRoot q (j + 1) ≠ 0 :=
    ((entry_13_11_1_product q hq0 hq1 0).1 (j + 1) (by omega)).1
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold ch13Correction
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  push_cast
  have hnC : (ch13PartialRoot q (j + 1) : ℂ) ≠ 0 := by
    exact_mod_cast hn
  field_simp [pow_ne_zero (2 * j + 1) hqC, hnC]
  ring

theorem c1393Product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (a : ℂ) :
    ch13Partial (q : ℂ) a =
      ∏' j : ℕ, (1 - a / (ch13PartialRoot q (j + 1) : ℂ)) := by
  have hs := (entry_13_11_1_product q hq0 hq1 a).2.2
  have he :
      ch13Partial (q : ℂ) a =
        ∏' j : ℕ,
          (1 + a * (q : ℂ) ^ (2 * j + 1) *
            (1 + ch13Correction q (j + 1))) := by
    unfold ch13Partial
    exact hs.tsum_eq
  rw [he]
  apply tprod_congr
  intro j
  exact c1393Factor_eq q hq0 hq1 a j

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem RamanujanLostNotebook.PartI.theorem_13_9_3_complete (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (z : ℂ) :
    ch13Partial (q : ℂ) z = 0 ↔ ∃ i : ℕ, 0 < i ∧ z = (ch13PartialRoot q i : ℂ) := by
  constructor
  · intro hz
    have hp := c1393Product q hq0 hq1 z
    have htp :
        (∏' j : ℕ, (1 - z / (ch13PartialRoot q (j + 1) : ℂ))) = 0 := by
      rw [← hp, hz]
    by_contra hno
    push Not at hno
    have hf (j : ℕ) :
        1 - z / (ch13PartialRoot q (j + 1) : ℂ) ≠ 0 := by
      intro hh
      have hn : ch13PartialRoot q (j + 1) ≠ 0 :=
        ((entry_13_11_1_product q hq0 hq1 0).1 (j + 1) (by omega)).1
      have hnC : (ch13PartialRoot q (j + 1) : ℂ) ≠ 0 := by
        exact_mod_cast hn
      have hd : z / (ch13PartialRoot q (j + 1) : ℂ) = 1 :=
        (sub_eq_zero.mp hh).symm
      have he : z = (ch13PartialRoot q (j + 1) : ℂ) := by
        have hd' := (div_eq_iff hnC).mp hd
        simpa using hd'
      exact hno (j + 1) (by omega) he
    have hne :
        (∏' j : ℕ, (1 - z / (ch13PartialRoot q (j + 1) : ℂ))) ≠ 0 := by
      simpa only [sub_eq_add_neg] using
        (tprod_one_add_ne_zero_of_summable
          (f := fun j : ℕ => -(z / (ch13PartialRoot q (j + 1) : ℂ)))
          (fun j => by simpa only [sub_eq_add_neg] using hf j)
          (c1393Factor_summable q hq0 hq1 z))
    exact hne htp
  · rintro ⟨i, hi, rfl⟩
    exact (c1393Root_spec q hq0 hq1 i hi).2.2


end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_9_3_locations`

Title: Partial-theta zero brackets and simplicity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.3, p. 304.
Follows from: `RNotes.P2M.PartI.theorem_13_9_3_complete` (zeros are exactly the `ch13PartialRoot`s)
and `RNotes.P2M.PartI.entry_13_11_1_product` (nonvanishing of the roots); route `.goedel/route-slurm-next.md` §1.
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped Topology

noncomputable section

/-- The `k`-th factor removed from the partial-theta product. -/
private def locG (q : ℝ) (k : ℕ) (a : ℂ) (j : ℕ) : ℂ :=
  if j = k then 0 else -(a / (ch13PartialRoot q (j+1) : ℂ))

/-- The cofactor product obtained by removing the `k`-th factor. -/
private def locg (q : ℝ) (k : ℕ) (a : ℂ) : ℂ :=
  ∏' j : ℕ, (1 + locG q k a j)

/-- A point in the `i`-th bracket lies between the two adjacent cuts. -/
private theorem loc_L1 (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (i : ℕ) (hi : 0 < i) (x : ℝ)
    (h1 : ch13PLo q i < x) (h2 : x < ch13PHi q i) :
    c1393Cut q (2*i) < x ∧ x < c1393Cut q (2*i - 2) := by
  by_cases hp : i % 2 = 1
  · have hL : c1393Cut q (2*i) < x := by
      simpa only [ch13PLo, if_pos hp, c1393Cut] using h1
    have hU : x < c1393Cut q (2*i - 2) := by
      have h2' : x < c1393Cut q (2*i - 1) := by
        simpa only [ch13PHi, if_pos hp, c1393Cut] using h2
      have hanti : c1393Cut q (2*i - 1) < c1393Cut q (2*i - 2) :=
        c1393Cut_anti q hq0 hq (by omega)
      linarith
    exact ⟨hL, hU⟩
  · have hL : c1393Cut q (2*i) < x := by
      have h1' : c1393Cut q (2*i - 1) < x := by
        simpa only [ch13PLo, if_neg hp, c1393Cut] using h1
      have hanti : c1393Cut q (2*i) < c1393Cut q (2*i - 1) :=
        c1393Cut_anti q hq0 hq (by omega)
      linarith
    have hU : x < c1393Cut q (2*i - 2) := by
      simpa only [ch13PHi, if_neg hp, c1393Cut] using h2
    exact ⟨hL, hU⟩

/-- Two brackets with the same point have the same index. -/
private theorem loc_L2 (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (x : ℝ)
    (hx : c1393Cut q (2*i) < x ∧ x < c1393Cut q (2*i - 2))
    (hy : c1393Cut q (2*j) < x ∧ x < c1393Cut q (2*j - 2)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exfalso
    have hle : 2*i ≤ 2*j - 2 := by omega
    have hanti : c1393Cut q (2*j - 2) ≤ c1393Cut q (2*i) :=
      (c1393Cut_anti q hq0 hq).antitone hle
    linarith [hx.1, hy.2, hanti]
  · exact h
  · exfalso
    have hle : 2*j ≤ 2*i - 2 := by omega
    have hanti : c1393Cut q (2*i - 2) ≤ c1393Cut q (2*j) :=
      (c1393Cut_anti q hq0 hq).antitone hle
    linarith [hy.1, hx.2, hanti]

/-- The only zero in the `i`-th bracket is `ch13PartialRoot q i`. -/
private theorem loc_L3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (i : ℕ) (hi : 0 < i) (y : ℝ)
    (hy : ch13PLo q i < y ∧ y < ch13PHi q i ∧ ch13Partial (q : ℂ) (y : ℂ) = 0) :
    y = ch13PartialRoot q i := by
  have hq : q < 1 := by linarith
  obtain ⟨j, hj, hyj⟩ := (theorem_13_9_3_complete q hq0 hq1 (y : ℂ)).1 hy.2.2
  have hyj' : y = ch13PartialRoot q j := by exact_mod_cast hyj
  have hs := c1393Root_spec q hq0 hq1 j hj
  have hxi := loc_L1 q hq0 hq i hi y hy.1 hy.2.1
  have hxj := loc_L1 q hq0 hq j hj (ch13PartialRoot q j) hs.1 hs.2.1
  have hxj' : c1393Cut q (2*j) < y ∧ y < c1393Cut q (2*j - 2) := by
    rw [hyj']
    exact hxj
  have hij : i = j := loc_L2 q hq0 hq i j hi hj y hxi hxj'
  rw [← hij] at hyj'
  exact hyj'

/-- The removed factor is bounded by `‖a‖ q^j`. -/
private theorem loc_D0 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (k : ℕ) (a : ℂ) (j : ℕ) :
    ‖locG q k a j‖ ≤ ‖a‖ * q^j := by
  by_cases hj : j = k
  · simp only [locG, hj, if_true, norm_zero]
    positivity
  · simp only [locG, hj, if_false]
    exact c1393Factor_bound q hq0 hq1 a j

/-- The removed factors are summable. -/
private theorem loc_D0' (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (k : ℕ) (a : ℂ) :
    Summable (fun j : ℕ => ‖locG q k a j‖) := by
  have hq : q < 1 := by linarith
  refine ((summable_geometric_of_lt_one hq0.le hq).mul_left ‖a‖).of_norm_bounded ?_
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact loc_D0 q hq0 hq1 k a j

/-- Splitting off the `i`-th factor of the partial-theta product. -/
private theorem loc_D1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (i : ℕ) (hi : 0 < i) (a : ℂ) :
    ch13Partial (q : ℂ) a =
      (1 - a / (ch13PartialRoot q i : ℂ)) * locg q (i-1) a := by
  let f : ℕ → ℂ := fun j => 1 - a / (ch13PartialRoot q (j+1) : ℂ)
  have hprod : ch13Partial (q : ℂ) a = ∏' j : ℕ, f j := by
    simpa only [f] using c1393Product q hq0 hq1 a
  rw [hprod]
  have hmulti : Multipliable (Function.update f (i-1) 1) := by
    have h : Multipliable (fun j => 1 + locG q (i-1) a j) :=
      multipliable_one_add_of_summable (loc_D0' q hq0 hq1 (i-1) a)
    refine Multipliable.congr h ?_
    intro j
    rw [Function.update_apply]
    by_cases hj : j = i - 1
    · simp only [if_pos hj, locG]
      simp
    · simp only [if_neg hj, locG, f]
      ring
  rw [Multipliable.tprod_eq_mul_tprod_ite' (i-1) hmulti]
  have hf : f (i-1) = 1 - a / (ch13PartialRoot q i : ℂ) := by
    simp [f, Nat.sub_add_cancel hi]
  have hg : (∏' j : ℕ, ite (j = i-1) 1 (f j)) = locg q (i-1) a := by
    unfold locg
    apply tprod_congr
    intro j
    rw [locG]
    by_cases hj : j = i - 1
    · simp only [if_pos hj]
      simp [f]
    · simp only [if_neg hj, f]
      ring
  rw [hf, hg]

/-- The cofactor at the root is nonzero. -/
private theorem loc_D2 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (i : ℕ) (hi : 0 < i) :
    locg q (i-1) (ch13PartialRoot q i : ℂ) ≠ 0 := by
  unfold locg
  refine tprod_one_add_ne_zero_of_summable ?_
    (loc_D0' q hq0 hq1 (i-1) (ch13PartialRoot q i : ℂ))
  intro j
  by_cases hj : j = i - 1
  · simp [locG, hj]
  · simp only [locG, hj, if_false]
    intro hzero
    have hdiv : (ch13PartialRoot q i : ℂ) / (ch13PartialRoot q (j+1) : ℂ) = 1 :=
      (add_neg_eq_zero.mp hzero).symm
    have hrootj : ch13PartialRoot q (j+1) ≠ 0 :=
      ((entry_13_11_1_product q hq0 hq1 0).1 (j+1) (by omega)).1
    have hrootjC : (ch13PartialRoot q (j+1) : ℂ) ≠ 0 := by exact_mod_cast hrootj
    have heqC : (ch13PartialRoot q i : ℂ) = (ch13PartialRoot q (j+1) : ℂ) := by
      field_simp [hrootjC] at hdiv
      exact hdiv
    have heq : ch13PartialRoot q i = ch13PartialRoot q (j+1) := by
      exact_mod_cast heqC
    have hs_i := c1393Root_spec q hq0 hq1 i hi
    have hs_j := c1393Root_spec q hq0 hq1 (j+1) (by omega)
    have hxi := loc_L1 q hq0 (by linarith) i hi (ch13PartialRoot q i) hs_i.1 hs_i.2.1
    have hxj := loc_L1 q hq0 (by linarith) (j+1) (by omega)
      (ch13PartialRoot q (j+1)) hs_j.1 hs_j.2.1
    have hxi' : c1393Cut q (2*i) < ch13PartialRoot q (j+1) ∧
        ch13PartialRoot q (j+1) < c1393Cut q (2*i - 2) := by
      rw [← heq]
      exact hxi
    have hij : i = j + 1 := loc_L2 q hq0 (by linarith) i (j+1) hi (by omega)
      (ch13PartialRoot q (j+1)) hxi' hxj
    omega

/-- The cofactor is continuous at the root. -/
private theorem loc_D3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (i : ℕ) (hi : 0 < i) :
    ContinuousAt (locg q (i-1)) (ch13PartialRoot q i : ℂ) := by
  unfold locg
  set r : ℂ := (ch13PartialRoot q i : ℂ)
  set R : ℝ := ‖r‖ + 1
  have hq : q < 1 := by linarith
  have hs : Summable (fun n : ℕ => R * q ^ n) :=
    (summable_geometric_of_lt_one hq0.le hq).mul_left R
  have hp : HasProdUniformlyOn
      (fun (n : ℕ) (a : ℂ) => 1 + locG q (i-1) a n)
      (fun a : ℂ => ∏' n : ℕ, (1 + locG q (i-1) a n))
      (Metric.closedBall r 1) := by
    apply Summable.hasProdUniformlyOn_nat_one_add
      (f := fun (n : ℕ) (a : ℂ) => locG q (i-1) a n)
      (isCompact_closedBall r 1) hs
    · refine Filter.Eventually.of_forall ?_
      intro n a ha
      have ha' : ‖a‖ ≤ R := by
        have hmem : dist a r ≤ 1 := by simpa using (Metric.mem_closedBall.mp ha)
        calc ‖a‖ = ‖a - r + r‖ := by rw [sub_add_cancel]
          _ ≤ ‖a - r‖ + ‖r‖ := norm_add_le _ _
          _ = dist a r + ‖r‖ := by rw [dist_eq_norm]
          _ ≤ ‖r‖ + 1 := by linarith
          _ = R := rfl
      calc ‖locG q (i-1) a n‖ ≤ ‖a‖ * q^n := loc_D0 q hq0 hq1 (i-1) a n
        _ ≤ R * q^n := by gcongr
    · intro n
      by_cases hn : n = i - 1
      · simp only [locG, hn, if_true]
        exact continuousOn_const
      · simp only [locG, hn, if_false]
        exact (continuous_id.div_const (ch13PartialRoot q (n+1) : ℂ)).neg.continuousOn
  have hpartial : ∀ N : ℕ, ContinuousOn
      (fun a : ℂ => ∏ j ∈ Finset.range N, (1 + locG q (i-1) a j))
      (Metric.closedBall r 1) := by
    intro N
    induction N with
    | zero =>
      simpa only [Finset.range_zero, Finset.prod_empty] using
        (continuousOn_const : ContinuousOn (fun _ : ℂ => (1 : ℂ)) (Metric.closedBall r 1))
    | succ N ih =>
      simp only [Finset.prod_range_succ]
      refine ih.mul ?_
      by_cases hn : N = i - 1
      · simp only [locG, hn, if_true]
        exact continuousOn_const.add continuousOn_const
      · simp only [locG, hn, if_false]
        exact continuousOn_const.add
          ((continuous_id.div_const (ch13PartialRoot q (N+1) : ℂ)).neg.continuousOn)
  have hc : ContinuousOn (fun a : ℂ => ∏' n : ℕ, (1 + locG q (i-1) a n))
      (Metric.closedBall r 1) := by
    apply hp.tendstoUniformlyOn_finsetRange.continuousOn
    exact (Filter.Eventually.of_forall hpartial).frequently
  exact hc.continuousAt (Metric.closedBall_mem_nhds r zero_lt_one)

/-- The partial theta has derivative `-(cofactor)/root` at the root. -/
private theorem loc_D4 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (i : ℕ) (hi : 0 < i) :
    HasDerivAt (ch13Partial (q : ℂ))
      (-(locg q (i-1) (ch13PartialRoot q i : ℂ)) / (ch13PartialRoot q i : ℂ))
      (ch13PartialRoot q i : ℂ) := by
  set r : ℂ := (ch13PartialRoot q i : ℂ)
  have hr : r ≠ 0 := by
    have h := ((entry_13_11_1_product q hq0 hq1 0).1 i hi).1
    have hC : (ch13PartialRoot q i : ℂ) ≠ 0 := by exact_mod_cast h
    simpa only [r] using hC
  have hp0 : ch13Partial (q : ℂ) r = 0 := by
    have h := (c1393Root_spec q hq0 hq1 i hi).2.2
    simpa only [r] using h
  have hD1 : ∀ a : ℂ, ch13Partial (q : ℂ) a = (1 - a / r) * locg q (i-1) a := by
    intro a
    have h := loc_D1 q hq0 hq1 i hi a
    simpa only [r] using h
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : (fun a : ℂ => slope (ch13Partial (q : ℂ)) r a) =ᶠ[𝓝[≠] r]
      (fun a : ℂ => -(locg q (i-1) a) / r) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : a ≠ r := Set.mem_compl_singleton_iff.mp ha
    have har : a - r ≠ 0 := sub_ne_zero.mpr ha'
    rw [slope_def_field, hp0, hD1 a, sub_zero, div_eq_div_iff har hr]
    have hk : (1 - a / r) * r = r - a := by
      rw [sub_mul, one_mul, div_mul_cancel₀ a hr]
    linear_combination (locg q (i-1) a) * hk
  have hlim : Tendsto (fun a : ℂ => -(locg q (i-1) a) / r) (𝓝[≠] r)
      (𝓝 (-(locg q (i-1) r) / r)) := by
    have h2 : Tendsto (locg q (i-1)) (𝓝[≠] r) (𝓝 (locg q (i-1) r)) :=
      (loc_D3 q hq0 hq1 i hi).tendsto.mono_left nhdsWithin_le_nhds
    exact (h2.neg).div_const r
  refine Tendsto.congr' ?_ hlim
  filter_upwards [hslope] with a ha
  exact ha.symm

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (i : ℕ) (hi : 0 < i) :
    (∃! x : ℝ, ch13PLo q i < x ∧ x < ch13PHi q i ∧ ch13Partial (q : ℂ) (x : ℂ) = 0) ∧
    deriv (ch13Partial (q : ℂ)) (ch13PartialRoot q i : ℂ) ≠ 0 := by
  have hq : q < 1 := by linarith
  constructor
  · exact ⟨ch13PartialRoot q i, c1393Root_spec q hq0 hq1 i hi,
      fun y hy => loc_L3 q hq0 hq1 i hi y hy⟩
  · have hD4 := loc_D4 q hq0 hq1 i hi
    have hD2 := loc_D2 q hq0 hq1 i hi
    have hr : (ch13PartialRoot q i : ℂ) ≠ 0 := by
      have h := ((entry_13_11_1_product q hq0 hq1 0).1 i hi).1
      exact_mod_cast h
    rw [hD4.deriv]
    exact div_ne_zero (neg_ne_zero.mpr hD2) hr
