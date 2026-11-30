-- Prove2me | solution 1 for norm_le_tsum_of_cf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:46.060409+00:00
-- url     : https://prove2.me/submissions/4d6c856e-f429-43a5-8bb3-041958a881a4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_98.hex_01.Thm_hasSum_cf_circle
public import Theorems.hex_be.hex_45.Thm_norm_exp_int_mul_I

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ (sphere 0 1)) {N : ℕ} {b : ℤ → ℂ}
    (hb : Summable fun m => ‖b m‖)
    (hcf : ∀ m, cf (fun θ => Φ (cexp (θ * I))) m = if N < m.natAbs then b m else 0) (θ : ℝ) :
    ‖Φ (cexp (θ * I))‖ ≤ ∑' m : ℤ, if N < m.natAbs then ‖b m‖ else 0 := by
  have hs : Summable fun m => ‖cf (fun θ => Φ (cexp (θ * I))) m‖ :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by
      rw [hcf]; split_ifs <;> simp)
  have h := hasSum_cf_circle hΦ hs θ
  rw [← h.tsum_eq]
  have hn : ∀ m : ℤ, ‖cf (fun θ => Φ (cexp (θ * I))) m * cexp (m * θ * I)‖ =
      if N < m.natAbs then ‖b m‖ else 0 := fun m => by
    rw [norm_mul, norm_exp_int_mul_I, mul_one, hcf]; split_ifs <;> simp
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · simp_rw [hn]
    exact hb.of_nonneg_of_le (fun m => by split_ifs <;> simp) (fun m => by split_ifs <;> simp)
  · simp_rw [hn]
