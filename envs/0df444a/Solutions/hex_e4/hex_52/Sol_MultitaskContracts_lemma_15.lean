-- Prove2me | solution 1 for MultitaskContracts.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:26:44.23304+00:00
-- url     : https://prove2.me/submissions/f742cb04-7481-4ed3-9aa0-adc2572d64c9

import Mathlib
import Definitions.hex_9a.hex_b5.Def_MultitaskContracts_Instance
import Definitions.hex_f8.hex_48.Def_MultitaskContracts_separable
import Definitions.hex_97.hex_d9.Def_MultitaskContracts_Instance_tSep

open MultitaskContracts

/-- Per-task utility: `p_k t_k − c_k` under effort, `q_k t_k` under shirking. -/
noncomputable def lemma15_f {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K)
    (tk : K → ℝ) (S : Finset K) (k : K) : ℝ :=
  if k ∈ S then I.p k * tk k - I.c k else I.q k * tk k

/-- By the marginals (eq. (1)), `E_S[t₀ + ∑_{k∈Y} t_k] = t₀ + ∑_k (p_k or q_k) t_k`. -/
theorem lemma15_expect {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) (t₀ : ℝ)
    (tk : K → ℝ) (S : Finset K) :
    I.toSetting.expect S (fun Y => t₀ + ∑ k ∈ Y, tk k) =
      t₀ + ∑ k, (if k ∈ S then I.p k else I.q k) * tk k := by
  have hmarg : ∀ k, ∑ Y, I.P S Y * (if k ∈ Y then tk k else 0) =
      (if k ∈ S then I.p k else I.q k) * tk k := by
    intro k
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    split_ifs with hk
    · rw [I.marginal_mem S k hk]
    · rw [I.marginal_not_mem S k hk]
  have hY : ∀ Y : Finset K, ∑ k ∈ Y, tk k = ∑ k, if k ∈ Y then tk k else 0 := by
    intro Y; rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [ContractSetting.expect, Instance.toSetting]
  simp_rw [hY, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, I.P_sum, one_mul, Finset.sum_comm]
  simp_rw [hmarg]

theorem lemma15_utility {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) (t₀ : ℝ)
    (tk : K → ℝ) (S : Finset K) :
    I.toSetting.expect S (fun Y => t₀ + ∑ k ∈ Y, tk k) - I.toSetting.cost S =
      t₀ + ∑ k, lemma15_f I tk S k := by
  rw [lemma15_expect]
  simp only [Instance.toSetting, Instance.cost, lemma15_f]
  have hc : ∑ k ∈ S, I.c k = ∑ k, if k ∈ S then I.c k else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hc, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- Under a separable contract implementing `K`, each task pays at least `c_k/(p_k − q_k)`. -/
theorem lemma15_tk_ge {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) (t₀ : ℝ)
    (tk : K → ℝ) (h : I.Implements (fun Y => t₀ + ∑ k ∈ Y, tk k) Finset.univ) (k : K) :
    I.c k / (I.p k - I.q k) ≤ tk k := by
  have hpq : 0 < I.p k - I.q k := sub_pos.2 (I.q_lt_p k)
  have h1 := h (Finset.univ.erase k)
  simp only [lemma15_utility] at h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (lemma15_f I tk Finset.univ) (Finset.mem_univ k)] at h1
  have : ∑ j ∈ Finset.univ.erase k, lemma15_f I tk (Finset.univ.erase k) j =
      ∑ j ∈ Finset.univ.erase k, lemma15_f I tk Finset.univ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [lemma15_f, Finset.ne_of_mem_erase hj]
  rw [this] at h1
  simp only [lemma15_f, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, if_false,
    Finset.mem_univ, if_true] at h1
  rw [div_le_iff₀ hpq]
  linarith

theorem lemma15_tSep_eq {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) :
    I.tSep = fun Y => 0 + ∑ k ∈ Y, I.c k / (I.p k - I.q k) := by
  funext Y; simp [Instance.tSep]

theorem lemma15_tSep_nonneg {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) (k : K) :
    0 ≤ I.c k / (I.p k - I.q k) :=
  div_nonneg (I.c_pos k).le (sub_pos.2 (I.q_lt_p k)).le

theorem lemma15_impl {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) :
    I.Implements I.tSep Finset.univ := by
  rw [lemma15_tSep_eq]
  intro S'
  rw [lemma15_utility, lemma15_utility]
  have : ∀ k, lemma15_f I (fun k => I.c k / (I.p k - I.q k)) S' k =
      lemma15_f I (fun k => I.c k / (I.p k - I.q k)) Finset.univ k := by
    intro k
    have hpq : I.p k - I.q k ≠ 0 := (sub_pos.2 (I.q_lt_p k)).ne'
    have e : I.p k * (I.c k / (I.p k - I.q k)) - I.c k = I.q k * (I.c k / (I.p k - I.q k)) := by
      field_simp; ring
    by_cases b : k ∈ S' <;> simp [lemma15_f, b, e]
  simp_rw [this]; exact le_refl _

/-- Any separable `t` implementing `K` costs at least `t_Sep` in expectation and at `Y = K`. -/
theorem lemma15_bounds {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K)
    (t : Finset K → ℝ) (ht : t ∈ separable K) (himp : I.Implements t Finset.univ) :
    I.toSetting.expect Finset.univ I.tSep ≤ I.toSetting.expect Finset.univ t ∧
      I.tSep Finset.univ ≤ t Finset.univ := by
  obtain ⟨t₀, tk, ht₀, -, hY⟩ := ht
  have heq : t = fun Y => t₀ + ∑ k ∈ Y, tk k := funext hY
  subst heq
  have hk := lemma15_tk_ge I t₀ tk himp
  refine ⟨?_, ?_⟩
  · rw [lemma15_tSep_eq, lemma15_expect, lemma15_expect]
    simp only [Finset.mem_univ, if_true, zero_add]
    have : ∑ k, I.p k * (I.c k / (I.p k - I.q k)) ≤ ∑ k, I.p k * tk k :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hk k) ((I.q_nonneg k).trans (I.q_lt_p k).le)
    linarith
  · simp only [Instance.tSep]
    have := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset K)) => hk k
    linarith

theorem solution {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) :
    I.tSep ∈ separable K ∧ I.Implements I.tSep Finset.univ ∧
    I.optMinPay (separable K) = ENNReal.ofReal (I.expect Finset.univ I.tSep) ∧
    I.optMinBudget (separable K) =
      ENNReal.ofReal ((Finset.univ : Finset (Finset K)).sup' Finset.univ_nonempty I.tSep) ∧
    ∀ B : ℝ, 0 ≤ B → I.optMinBudget (separable K) ≤ ENNReal.ofReal B →
      (∀ Y, I.tSep Y ≤ B) ∧
        I.optFixedBudget (separable K) B = ENNReal.ofReal (I.expect Finset.univ I.tSep) := by
  have hsep : I.tSep ∈ separable K :=
    ⟨0, fun k => I.c k / (I.p k - I.q k), le_refl _, lemma15_tSep_nonneg I,
      fun Y => by simp [Instance.tSep]⟩
  have himp := lemma15_impl I
  have hmono : ∀ Y, I.tSep Y ≤ I.tSep Finset.univ := fun Y =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y)
      fun k _ _ => lemma15_tSep_nonneg I k
  have hsup : (Finset.univ : Finset (Finset K)).sup' Finset.univ_nonempty I.tSep =
      I.tSep Finset.univ :=
    le_antisymm (Finset.sup'_le _ _ fun Y _ => hmono Y)
      (Finset.le_sup' I.tSep (Finset.mem_univ _))
  have hM0 : 0 ≤ I.tSep Finset.univ :=
    Finset.sum_nonneg fun k _ => lemma15_tSep_nonneg I k
  have LB : ∀ B, ENNReal.ofReal (I.expect Finset.univ I.tSep) ≤
      I.optFixedBudget (separable K) B := fun B =>
    le_iInf₂ fun t ht => ENNReal.ofReal_le_ofReal (lemma15_bounds I t ht.1 ht.2.1).1
  have UB : ∀ B, (∀ Y, I.tSep Y ≤ B) →
      I.optFixedBudget (separable K) B ≤ ENNReal.ofReal (I.expect Finset.univ I.tSep) :=
    fun B hB => iInf₂_le I.tSep ⟨hsep, himp, hB⟩
  have hbud : I.optMinBudget (separable K) = ENNReal.ofReal (I.tSep Finset.univ) := by
    apply le_antisymm
    · exact sInf_le ⟨_, hM0, rfl, (UB _ hmono).trans_lt ENNReal.ofReal_lt_top⟩
    · refine le_sInf ?_
      rintro x ⟨B, -, rfl, hlt⟩
      obtain ⟨t, hlt⟩ := iInf_lt_iff.1 hlt
      obtain ⟨ht, -⟩ := iInf_lt_iff.1 hlt
      exact ENNReal.ofReal_le_ofReal
        ((lemma15_bounds I t ht.1 ht.2.1).2.trans (ht.2.2 Finset.univ))
  refine ⟨hsep, himp, ?_, by rw [hbud, hsup], ?_⟩
  · apply le_antisymm
    · exact (iInf₂_le (I.tSep Finset.univ) hM0).trans (UB _ hmono)
    · exact le_iInf₂ fun B _ => LB B
  · intro B hB hle
    rw [hbud, ENNReal.ofReal_le_ofReal_iff hB] at hle
    have hY : ∀ Y, I.tSep Y ≤ B := fun Y => (hmono Y).trans hle
    exact ⟨hY, le_antisymm (UB B hY) (LB B)⟩
