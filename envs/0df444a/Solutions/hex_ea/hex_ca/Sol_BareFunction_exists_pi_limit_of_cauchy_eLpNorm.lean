-- Prove2me | solution 1 for BareFunction.exists_pi_limit_of_cauchy_eLpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:33:59.082737+00:00
-- url     : https://prove2.me/submissions/53e057ec-796f-41f6-97a3-cd4196093c99

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Theorems.hex_ae.hex_cb.Thm_BareFunction_memLp_of_tendsto_eLpNorm
import Theorems.hex_61.hex_c0.Thm_BareFunction_eLpNorm_pi_le_sum_component
import Theorems.hex_95.hex_e2.Thm_BareFunction_aestronglyMeasurable_pi_of_components
import Theorems.hex_6d.hex_dd.Thm_BareFunction_eLpNorm_pi_component_le
import Theorems.hex_e6.hex_cd.Thm_BareFunction_memLp_pi_component
import Theorems.hex_a9.hex_fe.Thm_BareFunction_tendsto_eLpNorm_pi_component

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open BareFunction
variable {d : ℕ}
set_option maxHeartbeats 6400000
namespace BareFunction
theorem _root_.solution
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {G : ℕ → α → (Fin d → ℝ)}
    (hG_memLp : ∀ n, MemLp (G n) p μ)
    (hG_cauchy : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (fun x => G nm.1 x - G nm.2 x) p μ) atTop (nhds 0)) :
    ∃ Gext : α → (Fin d → ℝ),
      MemLp Gext p μ ∧
      (∀ i : Fin d, MemLp (fun x => Gext x i) p μ) ∧
      Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ) atTop (nhds 0) ∧
      ∀ i : Fin d,
        Tendsto (fun n => eLpNorm (fun x => G n x i - Gext x i) p μ)
          atTop (nhds 0) := by
  let _ := hp_top
  haveI : Fact (1 ≤ p) := ⟨hp1⟩
  have hp : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1) hp1)
  have hcomp_cauchy : ∀ i : Fin d,
      Tendsto (fun nm : ℕ × ℕ =>
        eLpNorm (fun x => G nm.1 x i - G nm.2 x i) p μ) atTop (nhds 0) := by
    intro i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_cauchy
      (fun _ => bot_le) (fun nm => by
        show eLpNorm ((G nm.1 - G nm.2) · i) p μ ≤
          eLpNorm (fun x => G nm.1 x - G nm.2 x) p μ
        exact eLpNorm_pi_component_le i)
  have hcomp_memLp : ∀ n i, MemLp (fun x => G n x i) p μ :=
    fun n i => memLp_pi_component (hG_memLp n) i
  -- (Avoids the Lp type entirely — pure bare-function approach)
  have hcomp_limit : ∀ i : Fin d, ∃ g_i : α → ℝ,
      MemLp g_i p μ ∧
      Tendsto (fun n => eLpNorm (fun x => G n x i - g_i x) p μ) atTop (nhds 0) := by
    intro i
    -- Component sequence converges in measure (from eLpNorm convergence)
    -- Extract a.e. convergent subsequence, define limit, show convergence
    -- Riesz-Fischer via Mathlib's Lp.cauchy_complete_eLpNorm (bare functions, no Lp type).
    -- Step A: From pair-Cauchy, get controlled bound for each ε = (2⁻¹)^(k+1)
    have hcauchy_i := hcomp_cauchy i
    have hpair : ∀ k : ℕ, ∃ M : ℕ, ∀ n m, M ≤ n → M ≤ m →
        eLpNorm (fun x => G n x i - G m x i) p μ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      intro k
      have hε : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) := ENNReal.pow_pos (by norm_num) _
      obtain ⟨⟨N₁, N₂⟩, hNM⟩ := (ENNReal.tendsto_atTop_zero.mp hcauchy_i _ hε)
      exact ⟨max N₁ N₂, fun n m hn hm => hNM ⟨n, m⟩
        ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hm⟩⟩
    -- Step B: Make bounds nondecreasing
    choose M_raw hM_raw using hpair
    let M : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup M_raw
    have hM_ge : ∀ k, M_raw k ≤ M k :=
      fun k => Finset.le_sup (f := M_raw) (Finset.mem_range.mpr (Nat.lt_succ_of_le le_rfl))
    have hM_mono : Monotone M :=
      fun _ _ hab => Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))
    -- Step C: Reindexed sequence f_sub k = G (M k) · i satisfies controlled Cauchy
    let f_sub : ℕ → α → ℝ := fun k x => G (M k) x i
    have hf_sub_memLp : ∀ k, MemLp (f_sub k) p μ := fun k => hcomp_memLp (M k) i
    have hf_sub_cau : ∀ K n m, K ≤ n → K ≤ m →
        eLpNorm (f_sub n - f_sub m) p μ < (2⁻¹ : ℝ≥0∞) ^ K := by
      intro K n m hn hm
      -- eLpNorm ≤ (2⁻¹)^(K+1) < (2⁻¹)^K
      calc eLpNorm (f_sub n - f_sub m) p μ
          ≤ (2⁻¹ : ℝ≥0∞) ^ (K + 1) :=
            hM_raw K (M n) (M m) (le_trans (hM_ge K) (hM_mono hn))
              (le_trans (hM_ge K) (hM_mono hm))
        _ < (2⁻¹ : ℝ≥0∞) ^ K := by
            rw [pow_succ']
            calc (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ K
                < 1 * (2⁻¹ : ℝ≥0∞) ^ K :=
                  ENNReal.mul_lt_mul_left
                    (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) K).ne'
                    (by simp : (2⁻¹ : ℝ≥0∞) ^ K ≠ ⊤)
                    (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)
              _ = (2⁻¹ : ℝ≥0∞) ^ K := one_mul _
    -- Step D: Apply Mathlib's cauchy_complete_eLpNorm (bare-function Riesz-Fischer)
    have hB_sum : ∑' k, (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := by
      simp
    obtain ⟨g_lim, hg_lim_memLp, hg_lim_tendsto_sub⟩ :=
      MeasureTheory.Lp.cauchy_complete_eLpNorm (E := ℝ) hp1 hf_sub_memLp hB_sum hf_sub_cau
    -- Step E: Full sequence G n · i → g_lim (not just the subsequence)
    -- Key: for large K, ∀ n ≥ M K:
    --   eLpNorm(G n · i - g_lim) ≤ eLpNorm(G n · i - G (M K) · i) + eLpNorm(f_sub K - g_lim)
    --   where first term ≤ (2⁻¹)^(K+1) (from hM_raw) and second ≤ ε/2 (from hg_lim_tendsto_sub)
    refine ⟨g_lim, hg_lim_memLp, ?_⟩
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    -- Find K₁ with eLpNorm(f_sub k - g_lim) ≤ ε/2 for k ≥ K₁
    obtain ⟨K₁, hK₁⟩ := ENNReal.tendsto_atTop_zero.mp hg_lim_tendsto_sub (ε / 2)
      (ENNReal.half_pos hε.ne')
    -- Find K₂ with (2⁻¹)^(K₂+1) ≤ ε/2
    obtain ⟨K₂, hK₂⟩ := ENNReal.tendsto_atTop_zero.mp
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
      (ε / 2) (ENNReal.half_pos hε.ne')
    -- Take K = max K₁ K₂, threshold = M K
    let K := max K₁ K₂
    refine ⟨M K, fun n hn => ?_⟩
    -- n ≥ M K ≥ M_raw K, and M K ≥ M_raw K, so both n and M K satisfy the Cauchy bound
    have hn_ge : M_raw K ≤ n := le_trans (hM_ge K) hn
    have hMK_ge : M_raw K ≤ M K := hM_ge K
    calc eLpNorm (fun x => G n x i - g_lim x) p μ
        = eLpNorm ((fun x => G n x i - G (M K) x i) + (fun x => G (M K) x i - g_lim x)) p μ := by
          congr 1; ext x; simp [sub_add_sub_cancel]
      _ ≤ eLpNorm (fun x => G n x i - G (M K) x i) p μ +
            eLpNorm (fun x => G (M K) x i - g_lim x) p μ :=
          eLpNorm_add_le ((hcomp_memLp n i).sub (hcomp_memLp (M K) i)).aestronglyMeasurable
            ((hcomp_memLp (M K) i).sub hg_lim_memLp).aestronglyMeasurable hp1
      _ ≤ ε / 2 + ε / 2 := by
          gcongr
          · -- First term: ≤ (2⁻¹)^(K+1) ≤ ε/2
            calc eLpNorm (fun x => G n x i - G (M K) x i) p μ
                ≤ (2⁻¹ : ℝ≥0∞) ^ (K + 1) := hM_raw K n (M K) hn_ge hMK_ge
              _ ≤ ε / 2 := hK₂ (K + 1) (Nat.le_add_right K₂ 1 |>.trans
                  (Nat.add_le_add_right (le_max_right K₁ K₂) 1))
          · -- Second term: eLpNorm(f_sub K - g_lim) ≤ ε/2
            exact hK₁ K (le_max_left K₁ K₂)
      _ = ε := ENNReal.add_halves ε
  choose g_i hg_i_memLp hg_i_tendsto using hcomp_limit
  let Gext : α → (Fin d → ℝ) := fun x i => g_i i x
  -- ‖G n x - Gext x‖_sup ≤ ∑ i |G n x i - g_i i x| (sup ≤ sum for nonneg)
  -- so eLpNorm (G n - Gext) ≤ ∑ i eLpNorm (G n · i - g_i i) → 0
  have hG_tendsto : Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ)
      atTop (nhds 0) := by
    have hle : ∀ n, eLpNorm (fun x => G n x - Gext x) p μ ≤
        ∑ i : Fin d, eLpNorm (fun x => G n x i - g_i i x) p μ := by
      intro n
      exact eLpNorm_pi_le_sum_component hp1
        (fun i => (hcomp_memLp n i).sub (hg_i_memLp i) |>.aestronglyMeasurable)
    have hsum : Tendsto (fun n => ∑ i : Fin d,
        eLpNorm (fun x => G n x i - g_i i x) p μ) atTop (nhds 0) := by
      have h0 : (0 : ℝ≥0∞) = ∑ _i : Fin d, (0 : ℝ≥0∞) := by simp
      rw [h0]; exact tendsto_finset_sum Finset.univ (fun i _ => hg_i_tendsto i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) hle
  have hGext_aesm : AEStronglyMeasurable Gext μ :=
    aestronglyMeasurable_pi_of_components fun i => (hg_i_memLp i).aestronglyMeasurable
  have hGext_memLp : MemLp Gext p μ :=
    memLp_of_tendsto_eLpNorm hp1 hG_memLp hGext_aesm hG_tendsto
  exact ⟨Gext, hGext_memLp,
    fun i => memLp_pi_component hGext_memLp i,
    hG_tendsto,
    fun i => tendsto_eLpNorm_pi_component hG_tendsto i⟩
end BareFunction
