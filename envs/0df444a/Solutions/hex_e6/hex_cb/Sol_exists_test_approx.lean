-- Prove2me | solution 1 for exists_test_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:26.19413+00:00
-- url     : https://prove2.me/submissions/8b96a886-432e-4277-a7e8-65a756814e32

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f2.hex_ff.Thm_integral_sq_le_of_eLpNorm_le
public import Theorems.hex_dc.hex_23.Thm_cutB_mul_test
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_b8.hex_a5.Thm_abs_setIntegral_le_layer
public import Theorems.hex_6d.hex_41.Thm_cutB_eq_one
public import Theorems.hex_f3.hex_65.Thm_cutB_le_one
public import Theorems.hex_52.hex_ce.Thm_cutB_nonneg


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q ∈ testFunctions (ball (0 : ℂ) 1), ∫ x in ball (0 : ℂ) 1, (f x - q x) ^ 2 ≤ δ := by
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨g, hgc, hg, hfg⟩ := hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num)
    (show 0 < √(δ / 4) by positivity)
  have hgL : MemLp g 2 (volume.restrict (ball (0 : ℂ) 1)) := (hg.continuous.memLp_of_hasCompactSupport hgc).restrict _
  have h1 : ∫ x in ball (0 : ℂ) 1, (f x - g x) ^ 2 ≤ δ / 4 := by
    have := integral_sq_le_of_eLpNorm_le (hf.sub hgL) (Real.sqrt_nonneg _) hfg
    rwa [Real.sq_sqrt (by positivity)] at this
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set t := min (1 / 2) (δ / (4 * (2 * π) * (M ^ 2 + 1)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht2 : t ≤ 1 / 2 := min_le_left _ _
  refine ⟨_, cutB_mul_test hg hgc ht, ?_⟩
  have hq := cutB_mul_test hg hgc ht
  have hqL : MemLp (fun x => cutB t x * g x) 2 (volume.restrict (ball (0 : ℂ) 1)) := test_memLp hq
  -- the cutoff error
  have h2 : ∫ x in ball (0 : ℂ) 1, (g x - cutB t x * g x) ^ 2 ≤ δ / 4 := by
    have hint : IntegrableOn (fun x => (g x - cutB t x * g x) ^ 2) (ball (0 : ℂ) 1) :=
      (hgL.sub hqL).integrable_sq
    have hb := abs_setIntegral_le_layer ht ht2 (K := M ^ 2) (sq_nonneg _) hint
      (fun z _ => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h0 := cutB_nonneg t z
        have h1 := cutB_le_one t z
        have hgz : |g z| ≤ M := by simpa using hM z
        have : |g z - cutB t z * g z| ≤ M := by
          rw [show g z - cutB t z * g z = (1 - cutB t z) * g z by ring, abs_mul,
            abs_of_nonneg (by linarith)]
          nlinarith [abs_nonneg (g z)]
        calc (g z - cutB t z * g z) ^ 2 = |g z - cutB t z * g z| ^ 2 := (sq_abs _).symm
          _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2)
      (fun z hz hzA => by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
        simp only [annLayer, mem_setOf_eq, not_and_or, not_le] at hzA
        rcases hzA with h | h
        · rw [cutB_eq_one ht (by linarith)]; ring
        · nlinarith [norm_nonneg z])
    have hle : M ^ 2 * (2 * π * t) ≤ δ / 4 := by
      have htle : t ≤ δ / (4 * (2 * π) * (M ^ 2 + 1)) := min_le_right _ _
      calc M ^ 2 * (2 * π * t) ≤ (M ^ 2 + 1) * (2 * π) * t := by nlinarith [pi_pos]
        _ ≤ (M ^ 2 + 1) * (2 * π) * (δ / (4 * (2 * π) * (M ^ 2 + 1))) := by
          gcongr
        _ = δ / 4 := by field_simp
    exact (le_abs_self _).trans (hb.trans hle)
  have hint1 : IntegrableOn (fun x => (f x - g x) ^ 2) (ball (0 : ℂ) 1) :=
    (hf.sub hgL).integrable_sq
  have hint2 : IntegrableOn (fun x => (g x - cutB t x * g x) ^ 2) (ball (0 : ℂ) 1) :=
    (hgL.sub hqL).integrable_sq
  calc ∫ x in ball (0 : ℂ) 1, (f x - cutB t x * g x) ^ 2
      ≤ ∫ x in ball (0 : ℂ) 1, (2 * (f x - g x) ^ 2 + 2 * (g x - cutB t x * g x) ^ 2) := by
        refine setIntegral_mono_on (hf.sub hqL).integrable_sq
          ((hint1.const_mul 2).add (hint2.const_mul 2)) measurableSet_ball fun x _ => ?_
        nlinarith [sq_nonneg (f x - 2 * g x + cutB t x * g x)]
    _ = 2 * (∫ x in ball (0 : ℂ) 1, (f x - g x) ^ 2) +
          2 * ∫ x in ball (0 : ℂ) 1, (g x - cutB t x * g x) ^ 2 := by
        rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ δ := by linarith
