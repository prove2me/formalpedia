-- Prove2me | solution 1 for HADA.param_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:26:54.457136+00:00
-- url     : https://prove2.me/submissions/2d74f562-b4f9-49ff-8fe9-8abcdb22a238

import Definitions.hex_a2.hex_1e.Def_HADA_Param
import Definitions.hex_bd.hex_8a.Def_HADA_Defs
import Theorems.hex_dd.hex_a2.Thm_HADA_block_dp
set_option autoImplicit false
namespace HADA
lemma param_a_exists (α : ℝ) (hα0 : 0 < α) (hα : α ≤ 1 / 20) :
    ∃ a : ℕ, 1 / α ≤ (2 : ℝ) ^ a ∧ (a : ℝ) ≤ Real.log (1 / α) / Real.log 2 + 1 := by
  have h1 : (1 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have hlb : 0 ≤ Real.logb 2 (1 / α) := Real.logb_nonneg (by norm_num) h1
  refine ⟨⌈Real.logb 2 (1 / α)⌉₊, ?_, ?_⟩
  · have := Real.rpow_logb (b := 2) (x := 1 / α) (by norm_num) (by norm_num) (by positivity)
    calc 1 / α = (2 : ℝ) ^ Real.logb 2 (1 / α) := this.symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (1 / α)⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ (⌈Real.logb 2 (1 / α)⌉₊) := Real.rpow_natCast _ _
  · have := Nat.ceil_lt_add_one hlb
    have e : Real.logb 2 (1 / α) = Real.log (1 / α) / Real.log 2 := rfl
    rw [e] at this ⊢
    linarith
lemma param_mem (α : ℝ) (hα0 : 0 < α) (a : ℕ) (ha : 1 / α ≤ (2 : ℝ) ^ a) :
    (2 * a + 10) ∈ {p : ℕ | 2 ≤ p ∧ 4 * (p : ℝ) ≤ 2 ^ (p - 2) * α} := by
  refine ⟨by omega, ?_⟩
  have he : 2 * a + 10 - 2 = a + (a + 8) := by omega
  rw [he, pow_add]
  have h1 : 1 ≤ (2 : ℝ) ^ a * α := by rw [div_le_iff₀ hα0] at ha; linarith
  have h2 : ((a : ℝ) + 1) ≤ (2 : ℝ) ^ a := by
    have : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    exact_mod_cast this
  have h3 : (2 : ℝ) ^ (a + 8) = 256 * 2 ^ a := by rw [pow_add]; norm_num; ring
  have hpos : (0 : ℝ) ≤ 2 ^ (a + 8) := by positivity
  push_cast
  nlinarith
lemma param_set_nonempty (α : ℝ) (hα0 : 0 < α) (hα : α ≤ 1 / 20) :
    {p : ℕ | 2 ≤ p ∧ 4 * (p : ℝ) ≤ 2 ^ (p - 2) * α}.Nonempty := by
  obtain ⟨a, ha, -⟩ := param_a_exists α hα0 hα
  exact ⟨_, param_mem α hα0 a ha⟩
lemma param_p (α : ℝ) (hα0 : 0 < α) (hα : α ≤ 1 / 20) :
    3 ≤ pOf α ∧ 1 ≤ (2 : ℝ) ^ (pOf α - 2) * τOf α ∧ (2 : ℝ) ^ (pOf α - 2) * τOf α < 2 ∧
    (pOf α : ℝ) ≤ 3 * Real.log (1 / α) + 12 := by
  have hne := param_set_nonempty α hα0 hα
  have hmem := Nat.sInf_mem hne
  have hp : pOf α = sInf {p : ℕ | 2 ≤ p ∧ 4 * (p : ℝ) ≤ 2 ^ (p - 2) * α} := rfl
  rw [← hp] at hmem
  obtain ⟨hp2, hp4⟩ := hmem
  have hp3 : 3 ≤ pOf α := by
    by_contra h
    have : pOf α = 2 := by omega
    rw [this] at hp4
    norm_num at hp4
    linarith
  have hppos : (0 : ℝ) < pOf α := by exact_mod_cast (by omega : 0 < pOf α)
  have hτ : τOf α = α / (4 * pOf α) := rfl
  refine ⟨hp3, ?_, ?_, ?_⟩
  · rw [hτ, mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
  · have hnot := Nat.notMem_of_lt_sInf (s := {p : ℕ | 2 ≤ p ∧ 4 * (p : ℝ) ≤ 2 ^ (p - 2) * α})
      (m := pOf α - 1) (by rw [← hp]; omega)
    simp only [Set.mem_ofPred_eq, not_and, not_le] at hnot
    have h := hnot (by omega)
    have he : pOf α - 2 = (pOf α - 1 - 2) + 1 := by omega
    rw [he, pow_succ, hτ]
    have hc : ((pOf α - 1 : ℕ) : ℝ) = (pOf α : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hc] at h
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨a, ha, hab⟩ := param_a_exists α hα0 hα
    have hle := Nat.sInf_le (param_mem α hα0 a ha)
    rw [← hp] at hle
    have hle' : (pOf α : ℝ) ≤ 2 * a + 10 := by exact_mod_cast hle
    have hl2 := Real.log_two_gt_d9
    have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
    have : Real.log (1 / α) / Real.log 2 ≤ 1.5 * Real.log (1 / α) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
end HADA

set_option autoImplicit false
namespace HADA
section
variable (α ξ : ℝ) (k : ℕ)
lemma param_p_pos (hα0 : 0 < α) (hα : α ≤ 1 / 20) : (0 : ℝ) < pOf α := by
  have := (param_p α hα0 hα).1
  exact_mod_cast (by omega : 0 < pOf α)
lemma param_p_ge3 (hα0 : 0 < α) (hα : α ≤ 1 / 20) : (3 : ℝ) ≤ pOf α := by
  have := (param_p α hα0 hα).1
  exact_mod_cast this
lemma param_τ_pos (hα0 : 0 < α) (hα : α ≤ 1 / 20) : 0 < τOf α := by
  have := param_p_pos α hα0 hα
  unfold τOf; positivity
lemma param_4pτ (hα0 : 0 < α) (hα : α ≤ 1 / 20) : 4 * (pOf α : ℝ) * τOf α = α := by
  have := param_p_pos α hα0 hα
  unfold τOf; field_simp
lemma param_τ_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) : τOf α ≤ 1 / 240 := by
  have h3 := param_p_ge3 α hα0 hα
  have := param_4pτ α hα0 hα
  have := param_τ_pos α hα0 hα
  nlinarith
lemma param_B_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (e : ℕ) :
    (BOf α e : ℝ) ≤ 32 / ((4 : ℝ) ^ e * τOf α ^ 2) + 1 := by
  have := param_τ_pos α hα0 hα
  exact (Nat.ceil_lt_add_one (by positivity)).le
lemma param_B_ge (e : ℕ) : 32 / ((4 : ℝ) ^ e * τOf α ^ 2) ≤ BOf α e := Nat.le_ceil _
lemma param_B_mono (hα0 : 0 < α) (hα : α ≤ 1 / 20) (e : ℕ) : BOf α e ≤ BOf α 0 := by
  have := param_τ_pos α hα0 hα
  unfold BOf
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have : (1 : ℝ) ≤ 4 ^ e := one_le_pow₀ (by norm_num)
  simp only [pow_zero, one_mul]
  nlinarith [sq_nonneg (τOf α)]
lemma param_B0_ge (hα0 : 0 < α) (hα : α ≤ 1 / 20) : (1 : ℝ) ≤ BOf α 0 := by
  have h := param_B_ge α 0
  have := param_τ_le α hα0 hα
  have := param_τ_pos α hα0 hα
  simp only [pow_zero, one_mul] at h
  have : (1 : ℝ) ≤ 32 / τOf α ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith
lemma param_δ_pos (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) : 0 < δOf α ξ := by
  have := param_τ_pos α hα0 hα
  have := param_p_pos α hα0 hα
  unfold δOf; positivity
lemma param_δ_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) :
    δOf α ξ ≤ 1 / 4096 := by
  have := param_τ_pos α hα0 hα
  have := param_τ_le α hα0 hα
  have := param_p_pos α hα0 hα
  unfold δOf
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos (param_τ_pos α hα0 hα) hξ0]
lemma param_K_pos_ge (hα0 : 0 < α) (hα : α ≤ 1 / 20) :
    ((k : ℝ) + 1) ≤ KOf α k := by
  have hB := param_B0_ge α hα0 hα
  have hp := param_p_ge3 α hα0 hα
  unfold KOf
  push_cast
  have h1 : (k : ℝ) + 1 ≤ k + (pOf α : ℝ) * BOf α 0 := by nlinarith
  have h2 : (1 : ℝ) ≤ (FOf α k : ℝ) + 1 := by have : (0:ℝ) ≤ FOf α k := by positivity
                                              linarith
  nlinarith
lemma param_Larg_pos (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) :
    0 < 2 * (KOf α k : ℝ) * (pOf α + 1) / (ξ * δOf α ξ) := by
  have := param_K_pos_ge α k hα0 hα
  have := param_δ_pos α ξ hα0 hα hξ0
  have := param_p_pos α hα0 hα
  have : (0 : ℝ) < KOf α k := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  positivity
lemma param_L_ge_logδ (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) :
    Real.log (1 / δOf α ξ) ≤ LOf α ξ k := by
  have hK := param_K_pos_ge α k hα0 hα
  have hδ := param_δ_pos α ξ hα0 hα hξ0
  have hp := param_p_pos α hα0 hα
  unfold LOf
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hδ (by positivity)]
  have : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have h1 : ξ ≤ 2 * (KOf α k : ℝ) * (pOf α + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
lemma param_L_ge_one (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) :
    1 ≤ LOf α ξ k := by
  refine le_trans ?_ (param_L_ge_logδ α ξ k hα0 hα hξ0 hξ)
  have hδ := param_δ_pos α ξ hα0 hα hξ0
  have hδ' := param_δ_le α ξ hα0 hα hξ0 hξ
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [le_div_iff₀ hδ]
  nlinarith
lemma param_L_ge_ref (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) :
    Real.log (8 * ((k : ℝ) + 1) / (ξ / (pOf α + 1))) ≤ LOf α ξ k := by
  have hK := param_K_pos_ge α k hα0 hα
  have hδ := param_δ_pos α ξ hα0 hα hξ0
  have hδ' := param_δ_le α ξ hα0 hα hξ0 hξ
  have hp := param_p_pos α hα0 hα
  unfold LOf
  apply Real.log_le_log (by positivity)
  rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 8 * ((k : ℝ) + 1) * δOf α ξ ≤ 2 * KOf α k := by nlinarith
  have h2 : 0 < (pOf α + 1 : ℝ) * ξ := by positivity
  nlinarith
lemma param_L_pos (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) :
    0 < LOf α ξ k := by linarith [param_L_ge_one α ξ k hα0 hα hξ0 hξ]
lemma param_b_pos (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) :
    0 < bOf α ξ k := by
  have := param_L_pos α ξ k hα0 hα hξ0 hξ
  have := param_τ_pos α hα0 hα
  unfold bOf; positivity
lemma param_eps_pos (hα0 : 0 < α) (hα : α ≤ 1 / 20) (j : ℕ) : 0 < epsOf α j := by
  have := param_τ_pos α hα0 hα
  have := param_p_pos α hα0 hα
  unfold epsOf; split_ifs <;> positivity
lemma param_eps_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (j : ℕ) : epsOf α j ≤ 1 := by
  have := param_τ_le α hα0 hα
  have := param_p_ge3 α hα0 hα
  unfold epsOf; split_ifs
  · rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.sqrt (pOf α) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    nlinarith
  · linarith
lemma param_n_ge_E (j : ℕ) : 2 ^ 22 * LOf α ξ k / τOf α ^ 2 ≤ nOf α ξ k j :=
  le_trans (le_max_right _ _) (Nat.le_ceil _)
lemma param_n_ge_A (j : ℕ) :
    128 * Real.sqrt (CjOf (pOf α) k (BOf α) j * LOf α ξ k) / (bOf α ξ k * epsOf α j) ≤
      nOf α ξ k j :=
  le_trans (le_max_left _ _) (Nat.le_ceil _)
lemma param_n_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) (j : ℕ) :
    (nOf α ξ k j : ℝ) ≤
      128 * Real.sqrt (CjOf (pOf α) k (BOf α) j * LOf α ξ k) / (bOf α ξ k * epsOf α j) +
        2 ^ 22 * LOf α ξ k / τOf α ^ 2 + 1 := by
  have := param_L_pos α ξ k hα0 hα hξ0 hξ
  have := param_τ_pos α hα0 hα
  have := param_b_pos α ξ k hα0 hα hξ0 hξ
  have := param_eps_pos α hα0 hα j
  have h0 : 0 ≤ max (128 * Real.sqrt (CjOf (pOf α) k (BOf α) j * LOf α ξ k) /
      (bOf α ξ k * epsOf α j)) (2 ^ 22 * LOf α ξ k / τOf α ^ 2) :=
    le_trans (by positivity) (le_max_right _ _)
  have h1 := Nat.ceil_lt_add_one h0
  have h2 : 0 ≤ 128 * Real.sqrt (CjOf (pOf α) k (BOf α) j * LOf α ξ k) /
      (bOf α ξ k * epsOf α j) := by positivity
  have h3 : 0 ≤ 2 ^ 22 * LOf α ξ k / τOf α ^ 2 := by positivity
  unfold nOf
  have := max_le_add_of_nonneg h2 h3
  linarith
lemma param_n_ge_one (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) (j : ℕ) :
    1 ≤ nOf α ξ k j := by
  have hL := param_L_ge_one α ξ k hα0 hα hξ0 hξ
  have hτ := param_τ_pos α hα0 hα
  have hτ1 := param_τ_le α hα0 hα
  have h := param_n_ge_E α ξ k j
  have : (1 : ℝ) ≤ 2 ^ 22 * LOf α ξ k / τOf α ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  exact_mod_cast le_trans this h
lemma param_n_le_N (j : Fin (pOf α)) : nOf α ξ k j ≤ NOf α ξ k := by
  unfold NOf
  exact Finset.single_le_sum (f := fun j : Fin (pOf α) => nOf α ξ k j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
lemma param_N_ge (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) :
    2 ^ 22 * LOf α ξ k / τOf α ^ 2 ≤ NOf α ξ k := by
  have h3 := (param_p α hα0 hα).1
  have := param_n_le_N α ξ k ⟨0, by omega⟩
  exact le_trans (param_n_ge_E α ξ k 0) (by exact_mod_cast this)
lemma param_N_pos (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) :
    (0 : ℝ) < NOf α ξ k := by
  have h3 := (param_p α hα0 hα).1
  have h4 : nOf α ξ k 0 ≤ NOf α ξ k := param_n_le_N α ξ k ⟨0, by omega⟩
  have := param_n_ge_one α ξ k hα0 hα hξ0 hξ 0
  exact_mod_cast (by omega : 0 < NOf α ξ k)
end
end HADA

set_option autoImplicit false
namespace HADA
lemma param_budget_abs (X C L ld ε : ℝ) (hX : 0 ≤ X) (hC : 0 ≤ C) (hL : 1 ≤ L) (_hld0 : 0 ≤ ld)
    (hld : ld ≤ L) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h : X * Real.sqrt (C * L) ≤ 13 * ε / 128) :
    X * Real.sqrt (2 * C * ld) + C * X ^ 2 / 2 ≤ ε := by
  set s := Real.sqrt (C * L) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = C * L := Real.sq_sqrt (by positivity)
  have h1 : Real.sqrt (2 * C * ld) ≤ 2 * s := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [mul_pow, hs2]; nlinarith
  have h2 : X * Real.sqrt (2 * C * ld) ≤ 2 * (X * s) := by
    calc X * Real.sqrt (2 * C * ld) ≤ X * (2 * s) := mul_le_mul_of_nonneg_left h1 hX
      _ = 2 * (X * s) := by ring
  have h3 : C * X ^ 2 ≤ (X * s) ^ 2 := by
    rw [mul_pow, hs2]; nlinarith [sq_nonneg X, mul_nonneg hC (sq_nonneg X)]
  have h4 : (X * s) ^ 2 ≤ (13 * ε / 128) ^ 2 := by
    have : 0 ≤ X * s := by positivity
    nlinarith
  nlinarith
section
variable (α ξ : ℝ) (k : ℕ)
lemma param_eps0_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20)
    (j : Fin (mkPrm α ξ k).p) :
    eps0 (mkPrm α ξ k) j ≤ 13 / (nOf α ξ k j * bOf α ξ k) := by
  have hb := param_b_pos α ξ k hα0 hα hξ0 hξ
  have hN := param_N_pos α ξ k hα0 hα hξ0 hξ
  have hn1 := param_n_ge_one α ξ k hα0 hα hξ0 hξ j
  have hnN : (nOf α ξ k j : ℝ) ≤ NOf α ξ k := by exact_mod_cast param_n_le_N α ξ k j
  have hn : (0 : ℝ) < nOf α ξ k j := by exact_mod_cast hn1
  have key : eps0 (mkPrm α ξ k) j = 3 * (⌈(16 / ((nOf α ξ k j : ℕ) : ℝ)) /
      (1 / ((NOf α ξ k : ℕ) : ℝ))⌉₊ : ℝ) / (4 * bOf α ξ k * ((NOf α ξ k : ℕ) : ℝ)) := rfl
  rw [key]
  set n : ℝ := ((nOf α ξ k j : ℕ) : ℝ)
  set N : ℝ := ((NOf α ξ k : ℕ) : ℝ)
  set b := bOf α ξ k
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (16 / n) / (1 / N) by positivity)
  set c : ℝ := (⌈(16 / n) / (1 / N)⌉₊ : ℝ)
  have e : (16 / n) / (1 / N) * n = 16 * N := by field_simp
  have h1 : c * n ≤ 16 * N + n := by
    have := mul_lt_mul_of_pos_right hc hn
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hb.le]
lemma param_dp (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20)
    (j : Fin (mkPrm α ξ k).p) :
    eps0 (mkPrm α ξ k) j *
        Real.sqrt (2 * compCount (mkPrm α ξ k) j * Real.log (1 / δOf α ξ)) +
      compCount (mkPrm α ξ k) j * eps0 (mkPrm α ξ k) j ^ 2 / 2 ≤ epsOf α j := by
  have hb := param_b_pos α ξ k hα0 hα hξ0 hξ
  have hL := param_L_ge_one α ξ k hα0 hα hξ0 hξ
  have hε := param_eps_pos α hα0 hα j
  have hε1 := param_eps_le α hα0 hα j
  have hn1 := param_n_ge_one α ξ k hα0 hα hξ0 hξ j
  have hn : (0 : ℝ) < nOf α ξ k j := by exact_mod_cast hn1
  have hδ := param_δ_pos α ξ hα0 hα hξ0
  have hδ1 := param_δ_le α ξ hα0 hα hξ0 hξ
  have hX := param_eps0_le α ξ k hα0 hα hξ0 hξ j
  have hN := param_N_pos α ξ k hα0 hα hξ0 hξ
  have hX0 : 0 ≤ eps0 (mkPrm α ξ k) j :=
    div_nonneg (by positivity) (show (0:ℝ) ≤ 4 * bOf α ξ k * NOf α ξ k by positivity)
  have hA := param_n_ge_A α ξ k j
  have hcc : (compCount (mkPrm α ξ k) j : ℝ) = (CjOf (pOf α) k (BOf α) j : ℝ) := rfl
  apply param_budget_abs _ _ (LOf α ξ k) _ _ hX0 (by positivity) hL
    (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)) (param_L_ge_logδ α ξ k hα0 hα hξ0 hξ)
    hε.le hε1
  rw [hcc]
  set s := Real.sqrt ((CjOf (pOf α) k (BOf α) j : ℝ) * LOf α ξ k)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hA' : 128 * s ≤ nOf α ξ k j * (bOf α ξ k * epsOf α j) := by
    rwa [div_le_iff₀ (by positivity)] at hA
  calc eps0 (mkPrm α ξ k) j * s ≤ 13 / (nOf α ξ k j * bOf α ξ k) * s :=
        mul_le_mul_of_nonneg_right hX hs0
    _ ≤ 13 * epsOf α j / 128 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
lemma param_noise (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) :
    (Fintype.card (Comp (mkPrm α ξ k)) : ℝ) * ((mkPrm α ξ k).F + 1) *
        (2 * Real.exp (-(((mkPrm α ξ k).τ / 64) / (mkPrm α ξ k).γ) / (mkPrm α ξ k).σ)) ≤
      ξ / ((mkPrm α ξ k).p + 1) := by
  have hcard : (Fintype.card (Comp (mkPrm α ξ k)) : ℝ) * ((mkPrm α ξ k).F + 1) = KOf α k := by
    unfold Comp
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    show (((k + pOf α * BOf α 0 : ℕ) : ℝ)) * (((FOf α k : ℕ) : ℝ) + 1) = (KOf α k : ℝ)
    unfold KOf; push_cast; ring
  have hb := param_b_pos α ξ k hα0 hα hξ0 hξ
  have hL := param_L_pos α ξ k hα0 hα hξ0 hξ
  have hN := param_N_pos α ξ k hα0 hα hξ0 hξ
  have hτ := param_τ_pos α hα0 hα
  have he : ((mkPrm α ξ k).τ / 64) / (mkPrm α ξ k).γ / (mkPrm α ξ k).σ = LOf α ξ k := by
    show (τOf α / 64) / (1 / (NOf α ξ k : ℝ)) / (4 * bOf α ξ k * NOf α ξ k) = LOf α ξ k
    unfold bOf; field_simp; ring
  rw [hcard, neg_div, he, Real.exp_neg]
  have hZ := param_Larg_pos α ξ k hα0 hα hξ0
  have hδ := param_δ_pos α ξ hα0 hα hξ0
  have hδ1 := param_δ_le α ξ hα0 hα hξ0 hξ
  have hp := param_p_pos α hα0 hα
  have hK : (0 : ℝ) < KOf α k := by
    linarith [param_K_pos_ge α k hα0 hα, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  unfold LOf
  rw [Real.exp_log hZ]
  show (KOf α k : ℝ) * (2 * (2 * (KOf α k : ℝ) * (pOf α + 1) / (ξ * δOf α ξ))⁻¹) ≤ ξ / (pOf α + 1)
  rw [inv_div]
  have e2 : (KOf α k : ℝ) * (2 * (ξ * δOf α ξ / (2 * KOf α k * (pOf α + 1)))) =
      ξ * δOf α ξ / (pOf α + 1) := by field_simp
  rw [e2]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
end
end HADA

set_option autoImplicit false
namespace HADA
section
variable (α ξ : ℝ) (k : ℕ)
lemma param_a20 (hα0 : 0 < α) (hα : α ≤ 1 / 20) : (20 : ℝ) ≤ 1 / α := by
  rw [le_div_iff₀ hα0]; linarith
lemma param_p_le_a (hα0 : 0 < α) (hα : α ≤ 1 / 20) : (pOf α : ℝ) ≤ 4 * (1 / α) := by
  have h := (param_p α hα0 hα).2.2.2
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 / α by positivity)
  have := param_a20 α hα0 hα
  linarith
lemma param_invτ (hα0 : 0 < α) (hα : α ≤ 1 / 20) : 1 / τOf α = 4 * pOf α * (1 / α) := by
  have := param_p_pos α hα0 hα
  unfold τOf; field_simp
lemma param_invτ_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) : 1 / τOf α ≤ 16 * (1 / α) ^ 2 := by
  rw [param_invτ α hα0 hα]
  have h := param_p_le_a α hα0 hα
  have ha : 0 ≤ 1 / α := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h ha]
lemma param_B0_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) : (BOf α 0 : ℝ) ≤ 8193 * (1 / α) ^ 4 := by
  have h := param_B_le α hα0 hα 0
  have hτ := param_τ_pos α hα0 hα
  have e : 32 / ((4 : ℝ) ^ 0 * τOf α ^ 2) = 32 * (1 / τOf α) ^ 2 := by field_simp
  rw [e] at h
  have hu := param_invτ_le α hα0 hα
  have hu0 : 0 ≤ 1 / τOf α := by positivity
  have h2 : (1 / τOf α) ^ 2 ≤ (16 * (1 / α) ^ 2) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have ha := param_a20 α hα0 hα
  have h4 : (1 : ℝ) ≤ (1 / α) ^ 4 := one_le_pow₀ (by linarith)
  nlinarith
lemma param_F1_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hk : 1 ≤ k) :
    (FOf α k : ℝ) + 1 ≤ 32794 * k * (1 / α) ^ 5 := by
  have hτ := param_τ_pos α hα0 hα
  have hp := param_p_le_a α hα0 hα
  have ha := param_a20 α hα0 hα
  have hu := param_invτ_le α hα0 hα
  have hu0 : 0 ≤ 1 / τOf α := by positivity
  have h2 : (1 / τOf α) ^ 2 ≤ (16 * (1 / α) ^ 2) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have hc : (⌈16 / τOf α ^ 2⌉₊ : ℝ) ≤ 4096 * (1 / α) ^ 4 + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 / τOf α ^ 2 by positivity)
    have e : 16 / τOf α ^ 2 = 16 * (1 / τOf α) ^ 2 := by field_simp
    rw [e] at this ⊢; nlinarith
  have hm : ((2 * pOf α - 1 : ℕ) : ℝ) ≤ 2 * pOf α := by
    have : 2 * pOf α - 1 ≤ 2 * pOf α := Nat.sub_le _ _
    exact_mod_cast this
  have hF : (FOf α k : ℝ) =
      ((2 * pOf α - 1 : ℕ) : ℝ) * ((k : ℝ) + (⌈16 / τOf α ^ 2⌉₊ : ℝ) + 1) + 1 := by
    unfold FOf; push_cast; ring
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hY : 0 ≤ (k : ℝ) + (⌈16 / τOf α ^ 2⌉₊ : ℝ) + 1 := by positivity
  have s1 := mul_le_mul_of_nonneg_right hm hY
  have s2 := mul_le_mul_of_nonneg_right (show 2 * (pOf α : ℝ) ≤ 8 * (1 / α) by linarith) hY
  have s3 : 8 * (1 / α) * ((k : ℝ) + (⌈16 / τOf α ^ 2⌉₊ : ℝ) + 1) ≤
      8 * (1 / α) * ((k : ℝ) + (4096 * (1 / α) ^ 4 + 1) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have ha5 : 1 / α ≤ (1 / α) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have ha50 : (0 : ℝ) ≤ (1 / α) ^ 5 := by positivity
  have t1 := mul_le_mul_of_nonneg_left ha5 hk0
  have t2 := mul_le_mul_of_nonneg_right hk1 ha50
  rw [hF]
  nlinarith
lemma param_K_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hk : 1 ≤ k) :
    (KOf α k : ℝ) ≤ 2 ^ 31 * (k : ℝ) ^ 2 * (1 / α) ^ 10 := by
  have hF := param_F1_le α k hα0 hα hk
  have hB := param_B0_le α hα0 hα
  have hp := param_p_le_a α hα0 hα
  have ha := param_a20 α hα0 hα
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have e : (KOf α k : ℝ) = ((k : ℝ) + pOf α * BOf α 0) * ((FOf α k : ℝ) + 1) := by
    unfold KOf; push_cast; ring
  rw [e]
  have hB0 : (0 : ℝ) ≤ BOf α 0 := by positivity
  have h1 : (pOf α : ℝ) * BOf α 0 ≤ 4 * (1 / α) * (8193 * (1 / α) ^ 4) :=
    mul_le_mul hp hB hB0 (by positivity)
  have ha5 : (1 : ℝ) ≤ (1 / α) ^ 5 := one_le_pow₀ (by linarith)
  have ha50 : (0 : ℝ) ≤ (1 / α) ^ 5 := by positivity
  have t1 := mul_le_mul_of_nonneg_left ha5 hk0
  have t2 := mul_le_mul_of_nonneg_right hk1 ha50
  have h2 : (k : ℝ) + pOf α * BOf α 0 ≤ 32773 * k * (1 / α) ^ 5 := by nlinarith
  have h3 := mul_le_mul h2 hF (by positivity) (by positivity)
  have hP : 0 ≤ (k : ℝ) ^ 2 * (1 / α) ^ 10 := by positivity
  calc _ ≤ 32773 * k * (1 / α) ^ 5 * (32794 * k * (1 / α) ^ 5) := h3
    _ ≤ 2 ^ 31 * (k : ℝ) ^ 2 * (1 / α) ^ 10 := by nlinarith
lemma param_L_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) (hk : 1 ≤ k) :
    LOf α ξ k ≤ 16 * Real.log (k / (α * ξ)) := by
  have hK := param_K_le α k hα0 hα hk
  have hK0 : (0 : ℝ) ≤ KOf α k := by positivity
  have hp := param_p_le_a α hα0 hα
  have hp0 := param_p_pos α hα0 hα
  have hu := param_invτ_le α hα0 hα
  have hτ := param_τ_pos α hα0 hα
  have ha := param_a20 α hα0 hα
  have hz := param_a20 ξ hξ0 hξ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have eZ : 2 * (KOf α k : ℝ) * (pOf α + 1) / (ξ * δOf α ξ) =
      8192 * KOf α k * (pOf α + 1) ^ 2 * (1 / τOf α) * (1 / ξ) ^ 2 := by
    unfold δOf; field_simp; ring
  have eX : (k : ℝ) / (α * ξ) = k * (1 / α) * (1 / ξ) := by field_simp
  have hZ := param_Larg_pos α ξ k hα0 hα hξ0
  have hX0 : (0 : ℝ) < k / (α * ξ) := by positivity
  have hZle : 2 * (KOf α k : ℝ) * (pOf α + 1) / (ξ * δOf α ξ) ≤ (k / (α * ξ)) ^ 16 := by
    rw [eZ, eX]
    have hp1 : (pOf α : ℝ) + 1 ≤ 5 * (1 / α) := by linarith
    have s1 : (8192 : ℝ) * KOf α k ≤ 8192 * (2 ^ 31 * (k : ℝ) ^ 2 * (1 / α) ^ 10) := by linarith
    have s2 : ((pOf α : ℝ) + 1) ^ 2 ≤ (5 * (1 / α)) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
    have s3 := mul_le_mul s1 s2 (by positivity) (by positivity)
    have s4 := mul_le_mul s3 hu (by positivity) (by positivity)
    have s5 := mul_le_mul_of_nonneg_right s4 (sq_nonneg (1 / ξ))
    refine le_trans s5 ?_
    have hP : 0 ≤ (k : ℝ) ^ 2 * (1 / α) ^ 14 * (1 / ξ) ^ 2 := by positivity
    have h14 : (20 : ℝ) ^ 14 ≤ (1 / ξ) ^ 14 := pow_le_pow_left₀ (by norm_num) hz 14
    have h2 : (400 : ℝ) ≤ (1 / α) ^ 2 := by nlinarith
    have h16 : (2 : ℝ) ^ 53 ≤ (1 / α) ^ 2 * (1 / ξ) ^ 14 := by
      calc (2 : ℝ) ^ 53 ≤ 400 * 20 ^ 14 := by norm_num
        _ ≤ (1 / α) ^ 2 * (1 / ξ) ^ 14 := mul_le_mul h2 h14 (by positivity) (by positivity)
    have hkk : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 16 := pow_le_pow_right₀ hk1 (by norm_num)
    have t1 := mul_le_mul_of_nonneg_right h16 hP
    have t2 := mul_le_mul_of_nonneg_right hkk
      (show (0 : ℝ) ≤ (1 / α) ^ 16 * (1 / ξ) ^ 16 by positivity)
    nlinarith [t1, t2]
  unfold LOf
  calc Real.log _ ≤ Real.log ((k / (α * ξ)) ^ 16) := Real.log_le_log hZ hZle
    _ = 16 * Real.log (k / (α * ξ)) := by rw [Real.log_pow]; norm_num
lemma param_ell (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) (hk : 1 ≤ k) :
    4 ≤ Real.log (k / (α * ξ)) ∧ Real.log (1 / α) ≤ Real.log (k / (α * ξ)) := by
  have ha := param_a20 α hα0 hα
  have hz := param_a20 ξ hξ0 hξ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have eX : (k : ℝ) / (α * ξ) = k * (1 / α) * (1 / ξ) := by field_simp
  have h1 : (20 : ℝ) ≤ k * (1 / ξ) := by nlinarith
  have ha0 : (0 : ℝ) ≤ 1 / α := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 ha0
  have hX1 : 20 * (1 / α) ≤ (k : ℝ) / (α * ξ) := by rw [eX]; nlinarith
  have hX0 : (0 : ℝ) < k / (α * ξ) := by positivity
  refine ⟨?_, Real.log_le_log (by positivity) (by linarith)⟩
  rw [Real.le_log_iff_exp_le hX0]
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ^ 4 < 3 ^ 4 :=
    pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
  rw [e]; nlinarith
lemma param_C_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (j : ℕ) (hj : j < pOf α) :
    (CjOf (pOf α) k (BOf α) j : ℝ) ≤
      10 ^ 7 * pOf α * (k + (1 / τOf α) ^ 2) * epsOf α j ^ 2 := by
  have hp3 := (param_p α hα0 hα).1
  have hlo := (param_p α hα0 hα).2.1
  have hhi := (param_p α hα0 hα).2.2.1
  have hτ := param_τ_pos α hα0 hα
  have hp0 := param_p_pos α hα0 hα
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have e4 : ∀ i : ℕ, (4 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 2 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  by_cases hj1 : j + 1 < pOf α
  · have hε : epsOf α j ^ 2 = 1 / ((2 : ℝ) ^ j) ^ 2 / pOf α := by
      unfold epsOf; rw [if_pos hj1, div_pow, mul_pow, Real.sq_sqrt hp0.le]; field_simp
    have ht0 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have ht : (2 : ℝ) ^ j * τOf α < 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega : j ≤ pOf α - 2)) hτ.le) hhi
    have htt : ((2 : ℝ) ^ j) ^ 2 ≤ 4 * (1 / τOf α) ^ 2 := by
      have h0 : (0 : ℝ) ≤ 2 ^ j * τOf α := by positivity
      have : ((2 : ℝ) ^ j * τOf α) ^ 2 ≤ 4 := by nlinarith
      rw [mul_pow] at this
      have e' : 4 * (1 / τOf α) ^ 2 = 4 / τOf α ^ 2 := by field_simp
      rw [e', le_div_iff₀ (by positivity)]; linarith
    have hBj : (BOf α j : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ 36 * (1 / τOf α) ^ 2 := by
      have hB := param_B_le α hα0 hα j
      rw [e4] at hB
      have e : (32 / (((2 : ℝ) ^ j) ^ 2 * τOf α ^ 2) + 1) * ((2 : ℝ) ^ j) ^ 2 =
          32 * (1 / τOf α) ^ 2 + ((2 : ℝ) ^ j) ^ 2 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg ((2 : ℝ) ^ j))]
    have hBj1 : 1 ≤ j → (BOf α (j - 1) : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ 132 * (1 / τOf α) ^ 2 := by
      intro h1
      have hB := param_B_le α hα0 hα (j - 1)
      have e5 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ (j - 1) * 4 := by
        rw [← e4, ← pow_succ]; congr 1; omega
      have h40 : (0 : ℝ) < (4 : ℝ) ^ (j - 1) := by positivity
      have e : (32 / ((4 : ℝ) ^ (j - 1) * τOf α ^ 2) + 1) * ((4 : ℝ) ^ (j - 1) * 4) =
          128 * (1 / τOf α) ^ 2 + ((2 : ℝ) ^ j) ^ 2 := by rw [e5]; field_simp; ring
      rw [e5] at htt ⊢
      nlinarith [mul_le_mul_of_nonneg_right hB (show (0 : ℝ) ≤ (4 : ℝ) ^ (j - 1) * 4 by positivity)]
    rw [hε]
    have e : 10 ^ 7 * (pOf α : ℝ) * (k + (1 / τOf α) ^ 2) * (1 / ((2 : ℝ) ^ j) ^ 2 / pOf α) =
        10 ^ 7 * (k + (1 / τOf α) ^ 2) / ((2 : ℝ) ^ j) ^ 2 := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    unfold CjOf
    rw [if_pos hj1]
    have hu0 : 0 ≤ (1 / τOf α) ^ 2 := by positivity
    split_ifs with h0 h1 h1
    · omega
    · subst h0; push_cast; simp only [pow_zero, one_pow, mul_one] at hBj ⊢; nlinarith
    · push_cast; nlinarith [hBj1 h1]
    · omega
  · have hjp : j + 1 = pOf α := by omega
    have hε : epsOf α j = τOf α / 512 := by unfold epsOf; rw [if_neg hj1]
    have hC : CjOf (pOf α) k (BOf α) j = BOf α (pOf α - 2) := by
      unfold CjOf
      rw [if_neg (by omega), if_pos (by omega), if_neg hj1]
      simp only [zero_add, add_zero]; congr 1; omega
    rw [hC, hε]
    have hB := param_B_le α hα0 hα (pOf α - 2)
    have h1 : 1 ≤ (4 : ℝ) ^ (pOf α - 2) * τOf α ^ 2 := by
      rw [e4, ← mul_pow]; nlinarith
    have hB33 : (BOf α (pOf α - 2) : ℝ) ≤ 33 := by
      have : 32 / ((4 : ℝ) ^ (pOf α - 2) * τOf α ^ 2) ≤ 32 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hp1 : (1 : ℝ) ≤ pOf α := by linarith [param_p_ge3 α hα0 hα]
    have h2 : (1 / τOf α) ^ 2 ≤ pOf α * (k + (1 / τOf α) ^ 2) := by
      have hu0 : 0 ≤ (1 / τOf α) ^ 2 := by positivity
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (τOf α / 512))
    have e : (1 / τOf α) ^ 2 * (τOf α / 512) ^ 2 = 1 / 262144 := by field_simp; norm_num
    rw [e] at h3
    nlinarith
end
end HADA

set_option autoImplicit false
namespace HADA
section
variable (α ξ : ℝ) (k : ℕ)
lemma param_A_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20)
    (j : Fin (pOf α)) :
    128 * Real.sqrt (CjOf (pOf α) k (BOf α) j * LOf α ξ k) / (bOf α ξ k * epsOf α j) ≤
      2 ^ 15 * 3163 * 8 * (pOf α : ℝ) ^ 2 * LOf α ξ k * (pOf α + LOf α ξ k) *
        (Real.sqrt k * (1 / α) + (1 / α) ^ 2) := by
  have hC := param_C_le α k hα0 hα j j.2
  have hτ := param_τ_pos α hα0 hα
  have hp0 := param_p_pos α hα0 hα
  have hp3 := param_p_ge3 α hα0 hα
  have hL := param_L_pos α ξ k hα0 hα hξ0 hξ
  have hε := param_eps_pos α hα0 hα j
  have hb := param_b_pos α ξ k hα0 hα hξ0 hξ
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hu0 : 0 ≤ 1 / τOf α := by positivity
  have hsk := Real.sqrt_nonneg (k : ℝ)
  have hC0 : (0 : ℝ) ≤ CjOf (pOf α) k (BOf α) j := by positivity
  have hsq : Real.sqrt (CjOf (pOf α) k (BOf α) j * LOf α ξ k) ≤
      epsOf α j * 3163 * Real.sqrt (pOf α) * (Real.sqrt k + 1 / τOf α) *
        Real.sqrt (LOf α ξ k) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (epsOf α j * 3163 * Real.sqrt (pOf α) * (Real.sqrt k + 1 / τOf α) *
        Real.sqrt (LOf α ξ k)) ^ 2 = 3163 ^ 2 * (epsOf α j ^ 2 * pOf α *
          (Real.sqrt k + 1 / τOf α) ^ 2 * LOf α ξ k) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt hL.le]; ring
    rw [e]
    have hku : (k : ℝ) + (1 / τOf α) ^ 2 ≤ (Real.sqrt k + 1 / τOf α) ^ 2 := by
      nlinarith [Real.sq_sqrt hk0, mul_nonneg hsk hu0]
    have t1 := mul_le_mul_of_nonneg_right hC hL.le
    have t2 := mul_le_mul_of_nonneg_left hku
      (show 0 ≤ epsOf α j ^ 2 * pOf α * LOf α ξ k by positivity)
    have t3 : 0 ≤ epsOf α j ^ 2 * pOf α * LOf α ξ k * (k + (1 / τOf α) ^ 2) := by positivity
    nlinarith
  have s1 : 128 * Real.sqrt (CjOf (pOf α) k (BOf α) j * LOf α ξ k) / (bOf α ξ k * epsOf α j) ≤
      128 * (epsOf α j * 3163 * Real.sqrt (pOf α) * (Real.sqrt k + 1 / τOf α) *
        Real.sqrt (LOf α ξ k)) / (bOf α ξ k * epsOf α j) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e1 : 128 * (epsOf α j * 3163 * Real.sqrt (pOf α) * (Real.sqrt k + 1 / τOf α) *
        Real.sqrt (LOf α ξ k)) / (bOf α ξ k * epsOf α j) =
      2 ^ 15 * 3163 * LOf α ξ k * (Real.sqrt (pOf α) * Real.sqrt (LOf α ξ k)) *
        ((Real.sqrt k + 1 / τOf α) * (1 / τOf α)) := by
    unfold bOf; field_simp; ring
  rw [e1] at s1
  have hX : Real.sqrt (pOf α) * Real.sqrt (LOf α ξ k) ≤ (pOf α + LOf α ξ k) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (pOf α) - Real.sqrt (LOf α ξ k)), Real.sq_sqrt hp0.le,
      Real.sq_sqrt hL.le]
  have hY : (Real.sqrt k + 1 / τOf α) * (1 / τOf α) ≤
      16 * (pOf α : ℝ) ^ 2 * (Real.sqrt k * (1 / α) + (1 / α) ^ 2) := by
    rw [param_invτ α hα0 hα]
    have ha0 : (0 : ℝ) ≤ 1 / α := by positivity
    have h1 : 4 * (pOf α : ℝ) ≤ 16 * (pOf α) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hsk ha0)
    nlinarith
  have hX0 : 0 ≤ Real.sqrt (pOf α) * Real.sqrt (LOf α ξ k) := by positivity
  have hY0 : 0 ≤ (Real.sqrt k + 1 / τOf α) * (1 / τOf α) := by positivity
  have s2 := mul_le_mul (mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 2 ^ 15 * 3163 * LOf α ξ k
    by positivity)) hY hY0 (by positivity)
  refine le_trans s1 (le_trans s2 (le_of_eq ?_))
  ring
lemma param_nj_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) (hk : 1 ≤ k)
    (j : Fin (pOf α)) :
    (nOf α ξ k j : ℝ) ≤ 2 * 10 ^ 13 * (Real.sqrt k * (1 / α) + (1 / α) ^ 2) *
      Real.log (k / (α * ξ)) ^ 4 := by
  have hn := param_n_le α ξ k hα0 hα hξ0 hξ j
  have hA := param_A_le α ξ k hα0 hα hξ0 hξ j
  have hτ := param_τ_pos α hα0 hα
  have hp0 := param_p_pos α hα0 hα
  have hL := param_L_pos α ξ k hα0 hα hξ0 hξ
  have hLl := param_L_le α ξ k hα0 hα hξ0 hξ hk
  have hl4 := (param_ell α ξ k hα0 hα hξ0 hξ hk).1
  have hl1 := (param_ell α ξ k hα0 hα hξ0 hξ hk).2
  have hpa := (param_p α hα0 hα).2.2.2
  set ℓ := Real.log (k / (α * ξ)) with hℓ
  have ha := param_a20 α hα0 hα
  have hl0 : 0 ≤ Real.log (1 / α) := Real.log_nonneg (by linarith)
  have hp6 : (pOf α : ℝ) ≤ 6 * ℓ := by linarith
  have hsk := Real.sqrt_nonneg (k : ℝ)
  set W := Real.sqrt k * (1 / α) + (1 / α) ^ 2 with hW
  have ha0 : (0 : ℝ) ≤ 1 / α := by positivity
  have hW0 : (1 / α) ^ 2 ≤ W := by have := mul_nonneg hsk ha0; linarith
  have hW400 : (400 : ℝ) ≤ W := by nlinarith
  have hE : 2 ^ 22 * LOf α ξ k / τOf α ^ 2 ≤ 2 ^ 26 * (pOf α : ℝ) ^ 2 * LOf α ξ k * W := by
    have e : 2 ^ 22 * LOf α ξ k / τOf α ^ 2 = 2 ^ 22 * LOf α ξ k * (1 / τOf α) ^ 2 := by
      field_simp
    rw [e, param_invτ α hα0 hα]
    have := mul_le_mul_of_nonneg_left hW0
      (show (0 : ℝ) ≤ 2 ^ 26 * (pOf α : ℝ) ^ 2 * LOf α ξ k by positivity)
    nlinarith
  have hp2 : (pOf α : ℝ) ^ 2 ≤ (6 * ℓ) ^ 2 := pow_le_pow_left₀ hp0.le hp6 2
  have hpl : (pOf α : ℝ) + LOf α ξ k ≤ 22 * ℓ := by linarith
  have hLpl : LOf α ξ k * (pOf α + LOf α ξ k) ≤ (16 * ℓ) * (22 * ℓ) :=
    mul_le_mul hLl hpl (by positivity) (by linarith)
  have hQ : (pOf α : ℝ) ^ 2 * (LOf α ξ k * (pOf α + LOf α ξ k)) ≤
      (6 * ℓ) ^ 2 * ((16 * ℓ) * (22 * ℓ)) := mul_le_mul hp2 hLpl (by positivity) (by positivity)
  have hR : (pOf α : ℝ) ^ 2 * LOf α ξ k ≤ (6 * ℓ) ^ 2 * (16 * ℓ) :=
    mul_le_mul hp2 hLl hL.le (by positivity)
  have hl3 : ℓ ^ 3 * 4 ≤ ℓ ^ 4 := by
    have : 0 ≤ ℓ ^ 3 := by positivity
    nlinarith
  have hl41 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ (by linarith)
  have hW0' : 0 ≤ W := by linarith
  have u1 := mul_le_mul_of_nonneg_right hQ hW0'
  have u2 := mul_le_mul_of_nonneg_right hR hW0'
  have u3 := mul_le_mul_of_nonneg_right hl3 hW0'
  have u4 := mul_le_mul hl41 (show (1 : ℝ) ≤ W by linarith) (by norm_num) (by positivity)
  nlinarith
lemma param_N_le (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) (hk : 1 ≤ k) :
    (NOf α ξ k : ℝ) ≤ 10 ^ 15 * (Real.sqrt k / α + 1 / α ^ 2) *
      Real.log (k / (α * ξ)) ^ 5 := by
  have hl4 := (param_ell α ξ k hα0 hα hξ0 hξ hk).1
  have hl1 := (param_ell α ξ k hα0 hα hξ0 hξ hk).2
  have hpa := (param_p α hα0 hα).2.2.2
  have ha := param_a20 α hα0 hα
  have hl0 : 0 ≤ Real.log (1 / α) := Real.log_nonneg (by linarith)
  have hp6 : (pOf α : ℝ) ≤ 6 * Real.log (k / (α * ξ)) := by linarith
  have hsum : (NOf α ξ k : ℝ) ≤ ∑ _j : Fin (pOf α), 2 * 10 ^ 13 *
      (Real.sqrt k * (1 / α) + (1 / α) ^ 2) * Real.log (k / (α * ξ)) ^ 4 := by
    unfold NOf; push_cast
    exact Finset.sum_le_sum (fun j _ => param_nj_le α ξ k hα0 hα hξ0 hξ hk j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have eW : Real.sqrt k / α + 1 / α ^ 2 = Real.sqrt k * (1 / α) + (1 / α) ^ 2 := by ring
  rw [eW]
  have hW0 : 0 ≤ 2 * 10 ^ 13 * (Real.sqrt k * (1 / α) + (1 / α) ^ 2) *
      Real.log (k / (α * ξ)) ^ 4 := by
    have := Real.sqrt_nonneg (k : ℝ)
    have : 0 ≤ Real.log (k / (α * ξ)) := by linarith
    positivity
  have := mul_le_mul_of_nonneg_right hp6 hW0
  have hW1 : 0 ≤ (Real.sqrt k * (1 / α) + (1 / α) ^ 2) * Real.log (k / (α * ξ)) ^ 5 := by
    have := Real.sqrt_nonneg (k : ℝ)
    have : 0 ≤ Real.log (k / (α * ξ)) := by linarith
    positivity
  nlinarith
end
end HADA

set_option autoImplicit false
namespace HADA
theorem param_facts (α ξ : ℝ) (k : ℕ) (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ)
    (hξ : ξ ≤ 1 / 20) (hk : 1 ≤ k) :
    let prm := mkPrm α ξ k
    2 ≤ prm.p ∧ 0 < prm.τ ∧ 4 * prm.p * prm.τ = α ∧ 0 < prm.γ ∧ prm.γ ≤ prm.τ / 64 ∧
    1 ≤ prm.σ ∧
    (∀ e, e + 1 < prm.p → prm.B e = ⌈32 / ((4 : ℝ) ^ e * prm.τ ^ 2)⌉₊) ∧
    (∀ e, e + 1 < prm.p → prm.B e ≤ prm.Bmax) ∧
    ((2 * prm.p - 1 : ℕ) : ℝ) * (prm.k + 16 / prm.τ ^ 2 + 1) < prm.F ∧
    (∀ j, 1 ≤ prm.n j) ∧
    (∀ j : Fin prm.p, eps0 prm j * Real.sqrt (2 * compCount prm j * Real.log (1 / δOf α ξ)) +
        compCount prm j * eps0 prm j ^ 2 / 2 ≤ epsOf α j) ∧
    (∀ j : Fin prm.p, 0 ≤ epsOf α j ∧ epsOf α j ≤ 1) ∧
    (∀ j : Fin prm.p, j.val + 1 < prm.p → epsOf α j = 1 / (2 ^ j.val * Real.sqrt prm.p)) ∧
    (∀ j : Fin prm.p, j.val + 1 = prm.p → epsOf α j = prm.τ / 512) ∧
    0 < δOf α ξ ∧ δOf α ξ < 1 ∧ δOf α ξ ≤ prm.τ / 64 * (ξ / (prm.p + 1)) / 64 ∧
    0 < prm.τ / 64 ∧ prm.τ / 64 < 1 ∧ 0 < ξ / (prm.p + 1) ∧ ξ / (prm.p + 1) < 1 ∧
    (∀ j : Fin prm.p, 1024 / (prm.τ / 64) ^ 2 *
        Real.log (8 * ((prm.k : ℝ) + 1) / (ξ / (prm.p + 1))) ≤ prm.n j) ∧
    (Fintype.card (Comp prm) : ℝ) * (prm.F + 1) *
        (2 * Real.exp (-((prm.τ / 64) / prm.γ) / prm.σ)) ≤ ξ / (prm.p + 1) := by
  intro prm
  have hp3 := (param_p α hα0 hα).1
  have hτ := param_τ_pos α hα0 hα
  have hτ1 := param_τ_le α hα0 hα
  have hp0 := param_p_pos α hα0 hα
  have hN := param_N_pos α ξ k hα0 hα hξ0 hξ
  have hNg := param_N_ge α ξ k hα0 hα hξ0 hξ
  have hL1 := param_L_ge_one α ξ k hα0 hα hξ0 hξ
  have hb := param_b_pos α ξ k hα0 hα hξ0 hξ
  have hδ := param_δ_pos α ξ hα0 hα hξ0
  have hδ1 := param_δ_le α ξ hα0 hα hξ0 hξ
  have hN2 : 2 ^ 22 / τOf α ^ 2 ≤ (NOf α ξ k : ℝ) := by
    have h0 : (0 : ℝ) ≤ 2 ^ 22 / τOf α ^ 2 := by positivity
    calc (2 : ℝ) ^ 22 / τOf α ^ 2 = 1 * (2 ^ 22 / τOf α ^ 2) := by ring
      _ ≤ LOf α ξ k * (2 ^ 22 / τOf α ^ 2) := mul_le_mul_of_nonneg_right hL1 h0
      _ = 2 ^ 22 * LOf α ξ k / τOf α ^ 2 := by ring
      _ ≤ _ := hNg
  have hNτ : 2 ^ 16 / τOf α ≤ τOf α / 64 * (NOf α ξ k : ℝ) := by
    have e : τOf α / 64 * (2 ^ 22 / τOf α ^ 2) = 2 ^ 16 / τOf α := by field_simp; ring
    rw [← e]; exact mul_le_mul_of_nonneg_left hN2 (by positivity)
  have h16 : (1 : ℝ) ≤ 2 ^ 16 / τOf α := by rw [le_div_iff₀ hτ]; linarith
  refine ⟨show 2 ≤ pOf α by omega, hτ, param_4pτ α hα0 hα,
    show (0 : ℝ) < 1 / (NOf α ξ k : ℝ) by positivity, ?_, ?_, fun e _ => rfl,
    fun e _ => param_B_mono α hα0 hα e, ?_, fun j => param_n_ge_one α ξ k hα0 hα hξ0 hξ j,
    fun j => param_dp α ξ k hα0 hα hξ0 hξ j,
    fun j => ⟨(param_eps_pos α hα0 hα j).le, param_eps_le α hα0 hα j⟩, ?_, ?_, hδ,
    show δOf α ξ < 1 by linarith, ?_, show 0 < τOf α / 64 by positivity,
    show τOf α / 64 < 1 by linarith, show 0 < ξ / ((pOf α : ℝ) + 1) by positivity, ?_, ?_,
    param_noise α ξ k hα0 hα hξ0 hξ⟩
  · show 1 / (NOf α ξ k : ℝ) ≤ τOf α / 64
    rw [div_le_iff₀ hN]; linarith
  · show (1 : ℝ) ≤ 4 * bOf α ξ k * NOf α ξ k
    have e : 4 * bOf α ξ k * (2 ^ 22 * LOf α ξ k / τOf α ^ 2) = 2 ^ 16 / τOf α := by
      have := param_L_pos α ξ k hα0 hα hξ0 hξ
      unfold bOf; field_simp; ring
    have := mul_le_mul_of_nonneg_left hNg (show 0 ≤ 4 * bOf α ξ k by positivity)
    linarith
  · show ((2 * pOf α - 1 : ℕ) : ℝ) * ((k : ℝ) + 16 / τOf α ^ 2 + 1) < (FOf α k : ℝ)
    have hF : (FOf α k : ℝ) =
        ((2 * pOf α - 1 : ℕ) : ℝ) * ((k : ℝ) + (⌈16 / τOf α ^ 2⌉₊ : ℝ) + 1) + 1 := by
      unfold FOf; push_cast; ring
    rw [hF]
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (16 / τOf α ^ 2))
      (show (0 : ℝ) ≤ ((2 * pOf α - 1 : ℕ) : ℝ) by positivity)
    nlinarith
  · intro j hj
    show epsOf α j = 1 / (2 ^ j.val * Real.sqrt (pOf α))
    unfold epsOf; rw [if_pos (show (j : ℕ) + 1 < pOf α from hj)]
  · intro j hj
    show epsOf α j = τOf α / 512
    have hj' : (j : ℕ) + 1 = pOf α := hj
    unfold epsOf; rw [if_neg (by omega)]
  · show δOf α ξ ≤ τOf α / 64 * (ξ / (pOf α + 1)) / 64
    unfold δOf; apply le_of_eq; field_simp; ring
  · show ξ / ((pOf α : ℝ) + 1) < 1
    rw [div_lt_one (by positivity)]; linarith
  · intro j
    show 1024 / (τOf α / 64) ^ 2 * Real.log (8 * ((k : ℝ) + 1) / (ξ / (pOf α + 1))) ≤
      (nOf α ξ k j : ℝ)
    have hr := param_L_ge_ref α ξ k hα0 hα hξ0 hξ
    have hE := param_n_ge_E α ξ k j
    have e : 1024 / (τOf α / 64) ^ 2 = 2 ^ 22 / τOf α ^ 2 := by field_simp; norm_num
    rw [e]
    have : 2 ^ 22 / τOf α ^ 2 * LOf α ξ k = 2 ^ 22 * LOf α ξ k / τOf α ^ 2 := by ring
    have h2 := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 2 ^ 22 / τOf α ^ 2 by positivity)
    linarith
theorem NOf_le : ∃ C0 : ℝ, ∀ α ξ : ℝ, 0 < α → α ≤ 1 / 20 → 0 < ξ → ξ ≤ 1 / 20 → ∀ k : ℕ, 1 ≤ k →
    (NOf α ξ k : ℝ) ≤ C0 * (Real.sqrt k / α + 1 / α ^ 2) * Real.log (k / (α * ξ)) ^ 5 :=
  ⟨10 ^ 15, fun α ξ hα0 hα hξ0 hξ k hk => param_N_le α ξ k hα0 hα hξ0 hξ hk⟩
end HADA

open MeasureTheory IsRandomnessNecessaryADA.Plain
open HADA
theorem solution (α ξ : ℝ) (k : ℕ) (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ)
    (hξ : ξ ≤ 1 / 20) (hk : 1 ≤ k) :
    let prm := mkPrm α ξ k
    2 ≤ prm.p ∧ 0 < prm.τ ∧ 4 * prm.p * prm.τ = α ∧ 0 < prm.γ ∧ prm.γ ≤ prm.τ / 64 ∧
    1 ≤ prm.σ ∧
    (∀ e, e + 1 < prm.p → prm.B e = ⌈32 / ((4 : ℝ) ^ e * prm.τ ^ 2)⌉₊) ∧
    (∀ e, e + 1 < prm.p → prm.B e ≤ prm.Bmax) ∧
    ((2 * prm.p - 1 : ℕ) : ℝ) * (prm.k + 16 / prm.τ ^ 2 + 1) < prm.F ∧
    (∀ j, 1 ≤ prm.n j) ∧
    -- privacy budget of every block
    (∀ j : Fin prm.p, eps0 prm j * Real.sqrt (2 * compCount prm j * Real.log (1 / δOf α ξ)) +
        compCount prm j * eps0 prm j ^ 2 / 2 ≤ epsOf α j) ∧
    -- the hypotheses of `refWeights` for every block, with accuracy `τ/64`, failure `ξ/(p+1)`
    (∀ j : Fin prm.p, 0 ≤ epsOf α j ∧ epsOf α j ≤ 1) ∧
    (∀ j : Fin prm.p, j.val + 1 < prm.p → epsOf α j = 1 / (2 ^ j.val * Real.sqrt prm.p)) ∧
    (∀ j : Fin prm.p, j.val + 1 = prm.p → epsOf α j = prm.τ / 512) ∧
    0 < δOf α ξ ∧ δOf α ξ < 1 ∧ δOf α ξ ≤ prm.τ / 64 * (ξ / (prm.p + 1)) / 64 ∧
    0 < prm.τ / 64 ∧ prm.τ / 64 < 1 ∧ 0 < ξ / (prm.p + 1) ∧ ξ / (prm.p + 1) < 1 ∧
    (∀ j : Fin prm.p, 1024 / (prm.τ / 64) ^ 2 *
        Real.log (8 * ((prm.k : ℝ) + 1) / (ξ / (prm.p + 1))) ≤ prm.n j) ∧
    -- noise budget
    (Fintype.card (Comp prm) : ℝ) * (prm.F + 1) *
        (2 * Real.exp (-((prm.τ / 64) / prm.γ) / prm.σ)) ≤ ξ / (prm.p + 1) := @HADA.param_facts α ξ k hα0 hα hξ0 hξ hk
