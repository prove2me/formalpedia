-- Prove2me | solution 1 for GMCPBandit.Regret.l1_ball_net
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:35:02.020018+00:00
-- url     : https://prove2.me/submissions/4f98ca23-cc2b-4375-8a80-8b38089a13cb

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- Rounding toward zero. -/
private noncomputable def netTrunc (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉

private lemma netTrunc_abs_le (x : ℝ) : |((netTrunc x : ℤ) : ℝ)| ≤ |x| := by
  unfold netTrunc
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr h)]
    exact Int.floor_le x
  · push_neg at h
    have h1 : ((⌈x⌉ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by simpa using h.le)
    rw [abs_of_neg h, abs_of_nonpos h1]
    linarith [Int.le_ceil x]

private lemma netTrunc_sub_lt (x : ℝ) : |x - ((netTrunc x : ℤ) : ℝ)| < 1 := by
  unfold netTrunc
  split_ifs with h
  · rw [abs_of_nonneg (by linarith [Int.floor_le x])]
    linarith [Int.lt_floor_add_one x]
  · rw [abs_of_nonpos (by linarith [Int.le_ceil x])]
    linarith [Int.ceil_lt_add_one x]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (b η : ℝ) (hb : 0 ≤ b) (hη : 0 < η) :
    ∃ N : Finset (Fin d → ℝ), (∀ ξ ∈ N, l1 ξ ≤ b) ∧
      ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∃ ξ' ∈ N, l1 (ξ - ξ') ≤ η := by
  classical
  set q : ℝ := η / (d + 1) with hq
  have hq0 : 0 < q := by positivity
  set N0 : ℤ := ⌈b / q⌉ with hN0
  let vec : (Fin d → ↥(Finset.Icc (-N0) N0)) → (Fin d → ℝ) := fun z i => q * ((z i : ℤ) : ℝ)
  refine ⟨(Finset.univ.image vec).filter (fun ξ => l1 ξ ≤ b), fun ξ hξ => (Finset.mem_filter.mp hξ).2,
    fun ξ hξ => ?_⟩
  have hcoord : ∀ i, |ξ i| ≤ b := fun i => by
    have : |ξ i| ≤ l1 ξ := by
      unfold l1
      exact Finset.single_le_sum (f := fun j => |ξ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hmem : ∀ i, netTrunc (ξ i / q) ∈ Finset.Icc (-N0) N0 := by
    intro i
    have h1 := netTrunc_abs_le (ξ i / q)
    have h2 : |ξ i / q| ≤ b / q := by
      rw [abs_div, abs_of_pos hq0]; exact div_le_div_of_nonneg_right (hcoord i) hq0.le
    have h3 : (b / q) ≤ (N0 : ℝ) := Int.le_ceil _
    have h4 : |((netTrunc (ξ i / q) : ℤ) : ℝ)| ≤ (N0 : ℝ) := by linarith
    rw [abs_le] at h4
    simp only [Finset.mem_Icc]
    constructor
    · have : ((-N0 : ℤ) : ℝ) ≤ ((netTrunc (ξ i / q) : ℤ) : ℝ) := by push_cast; linarith [h4.1]
      exact_mod_cast this
    · exact_mod_cast h4.2
  let z : Fin d → ↥(Finset.Icc (-N0) N0) := fun i => ⟨netTrunc (ξ i / q), hmem i⟩
  have hcoordle : ∀ i, |vec z i| ≤ |ξ i| := by
    intro i
    simp only [vec, z, abs_mul, abs_of_pos hq0]
    have := netTrunc_abs_le (ξ i / q)
    rw [abs_div, abs_of_pos hq0] at this
    calc q * |((netTrunc (ξ i / q) : ℤ) : ℝ)| ≤ q * (|ξ i| / q) :=
          mul_le_mul_of_nonneg_left this hq0.le
      _ = |ξ i| := by field_simp
  have hdiff : ∀ i, |ξ i - vec z i| ≤ q := by
    intro i
    simp only [vec, z]
    have := netTrunc_sub_lt (ξ i / q)
    have heq : ξ i - q * ((netTrunc (ξ i / q) : ℤ) : ℝ) = q * (ξ i / q - (netTrunc (ξ i / q) : ℝ)) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hq0]
    nlinarith
  refine ⟨vec z, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
  · calc l1 (vec z) ≤ l1 ξ := Finset.sum_le_sum fun i _ => hcoordle i
      _ ≤ b := hξ
  · calc l1 (ξ - vec z) = ∑ i, |ξ i - vec z i| := rfl
      _ ≤ ∑ _i : Fin d, q := Finset.sum_le_sum fun i _ => hdiff i
      _ = d * q := by simp
      _ ≤ η := by
        rw [hq, mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith

