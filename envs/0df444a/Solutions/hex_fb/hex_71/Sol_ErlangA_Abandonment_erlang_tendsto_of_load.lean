-- Prove2me | solution 1 for ErlangA.Abandonment.erlang_tendsto_of_load
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:20:07.593131+00:00
-- url     : https://prove2.me/submissions/76794cc9-2dfa-452f-8371-f73cefd9e29b

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Definitions.hex_7c.hex_86.Def_ErlangA_Abandonment_Model
import Theorems.hex_c9.hex_0e.Thm_ErlangA_Abandonment_probAbandon_monotone_patience
import Theorems.hex_69.hex_8e.Thm_ErlangA_Abandonment_probAbandon_tendsto_erlang
open Filter Topology ErlangA.Abandonment
noncomputable section

private def term (a : ℝ) (k : ℕ) := a^k / (k.factorial : ℝ)

private def back (N : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  if j ≤ N then ∏ i ∈ Finset.range j, ((N-i : ℕ) : ℝ) / a else 0

private lemma term_step {a : ℝ} (ha : 0 < a) (k : ℕ) :
    term a (k+1) * (((k+1 : ℕ) : ℝ) / a) = term a k := by
  unfold term
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [ha.ne', hf, hk] <;> ring

private lemma back_eq {N : ℕ} {a : ℝ} (ha : 0 < a) (j : ℕ) (hj : j ≤ N) :
    term a N * back N a j = term a (N-j) := by
  simp only [back, if_pos hj]
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ N := by omega
    rw [Finset.prod_range_succ, ← mul_assoc, ih hj']
    simpa only [show N-j = (N-(j+1))+1 by omega] using term_step ha (N-(j+1))

private lemma erlang_back {N : ℕ} {a : ℝ} (ha : 0 < a) :
    KellyStochasticNetworks.erlang a N = (∑' j, back N a j)⁻¹ := by
  have ht : 0 < term a N := by unfold term; positivity
  have hsum : term a N * (∑' j, back N a j) = ∑ j ∈ Finset.range (N+1), term a j := by
    rw [tsum_eq_sum (f := back N a) (s := Finset.range (N+1)) (fun j hj => if_neg (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj : ¬ j ≤ N)), Finset.mul_sum]
    calc
      _ = ∑ j ∈ Finset.range (N+1), term a (N-j) := Finset.sum_congr rfl fun j hj => back_eq ha j (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj)
      _ = _ := by simpa using Finset.sum_range_reflect (term a) (N+1)
  change term a N / (∑ j ∈ Finset.range (N+1), term a j) = _
  rw [← hsum, div_mul_eq_div_div, div_self ht.ne', one_div]

private lemma blocking_limit (a : ℕ → ℝ) (ρ : ℝ) (hρ : 1 < ρ)
    (hs : Tendsto (fun N : ℕ => a N / (N : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun N => KellyStochasticNetworks.erlang (a N) N) atTop (𝓝 (1-1/ρ)) := by
  have hρp : 0 < ρ := zero_lt_one.trans hρ
  have hr : Tendsto (fun N : ℕ => (N : ℝ) / a N) atTop (𝓝 (1 / ρ)) := by
    simpa only [inv_div, one_div] using hs.inv₀ hρp.ne'
  have ha : ∀ᶠ N : ℕ in atTop, 0 < a N := by
    filter_upwards [hs.eventually_const_lt hρp, eventually_ge_atTop (1 : ℕ)] with N h hN
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (by omega : 0 < N))).mp h
  have hfactor (i : ℕ) : Tendsto (fun N : ℕ => ((N-i : ℕ) : ℝ) / a N) atTop (𝓝 (1 / ρ)) := by
    have hz := tendsto_one_div_atTop_nhds_zero_nat.const_mul (i : ℝ)
    have h : Tendsto (fun N : ℕ => (1 - (i : ℝ) * (1/(N:ℝ))) * ((N:ℝ)/a N)) atTop (𝓝 (1/ρ)) := by
      simpa only [mul_zero, sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).mul hr
    apply h.congr'
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop (1 : ℕ), ha] with N hi hN hp
    rw [Nat.cast_sub hi]
    have hNp : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp [hNp, hp.ne'] <;> ring
  have hpoint (j : ℕ) : Tendsto (fun N => back N (a N) j) atTop (𝓝 ((1/ρ)^j)) := by
    have h := tendsto_finset_prod (Finset.range j) (fun i _ => hfactor i)
    apply (show Tendsto (fun N : ℕ => ∏ i ∈ Finset.range j, ((N-i : ℕ) : ℝ)/a N) atTop (𝓝 ((1/ρ)^j)) by simpa using h).congr'
    filter_upwards [eventually_ge_atTop j] with N hj
    simp [back, hj]
  have hrlt : 1/ρ < 1 := (div_lt_one hρp).2 hρ
  obtain ⟨q, hq, hq1⟩ := exists_between hrlt
  have hr0 : 0 ≤ 1/ρ := by positivity
  have hq0 := hr0.trans hq.le
  have hden : Tendsto (fun N => ∑' j, back N (a N) j) atTop (𝓝 (∑' j : ℕ, (1/ρ)^j)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hq0 hq1) hpoint
    filter_upwards [hr.eventually_le_const hq, ha] with N hN hp j
    by_cases hj : j ≤ N
    · rw [back, if_pos hj, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) hp.le))]
      calc
        _ ≤ ∏ _i ∈ Finset.range j, q := Finset.prod_le_prod (fun i _ => div_nonneg (Nat.cast_nonneg _) hp.le) fun i _ => (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N i)) hp.le).trans hN
        _ = _ := by simp
    · simpa [back, hj] using pow_nonneg hq0 j
  rw [tsum_geometric_of_lt_one hr0 hrlt] at hden
  have hne : 1-1/ρ ≠ 0 := (sub_pos.mpr hrlt).ne'
  have hinv := hden.inv₀ (inv_ne_zero hne)
  rw [inv_inv] at hinv
  apply hinv.congr'
  filter_upwards [ha] with N hp
  exact (erlang_back hp).symm

theorem solution (μ ρ : ℝ) (lam θN : ℕ → ℝ) (hμ : 0 < μ) (hρ : 1 < ρ)
    (hθN : ∀ N : ℕ, 1 ≤ N → 0 < θN N)
    (hload : Tendsto (fun N : ℕ => (lam N - (N : ℝ) * μ * ρ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => KellyStochasticNetworks.erlang (lam N / μ) N) atTop
        (𝓝 (1 - 1 / ρ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        probAbandon N (lam N) μ (θN N) ≤ 1 - 1 / ρ + ε := by
  have hs : Tendsto (fun N : ℕ => lam N / μ / (N : ℝ)) atTop (𝓝 ρ) := by
    have h := (hload.div_const μ).add (tendsto_const_nhds (x := ρ))
    simp only [zero_div, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNp : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp [hNp, hμ.ne'] <;> ring
  have hBlock := blocking_limit (fun N => lam N / μ) ρ hρ hs
  refine ⟨hBlock, ?_⟩
  intro ε hε
  have herr := hload.eventually_const_lt (neg_lt_zero.mpr (mul_pos hμ (zero_lt_one.trans hρ)))
  have hupper := hBlock.eventually_le_const (show 1 - 1 / ρ < 1 - 1 / ρ + ε by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℕ), herr, hupper] with N hN he hB
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < lam N := by nlinarith only [(lt_div_iff₀ hNr).mp he]
  refine le_trans ?_ hB
  apply ge_of_tendsto (probAbandon_tendsto_erlang N hN (lam N) μ hlam hμ)
  filter_upwards [eventually_ge_atTop (θN N)] with t ht
  exact probAbandon_monotone_patience N hN (lam N) μ hlam hμ (hθN N hN) ((hθN N hN).trans_le ht) ht
