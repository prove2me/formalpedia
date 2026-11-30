-- Prove2me | solution 1 for RamanujanNested.limitValNS_functional_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:03:55.891901+00:00
-- url     : https://prove2.me/submissions/34c50d72-ac63-49b7-ba51-e488c8db233d

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_d9.hex_c9.Thm_RamanujanNested_altSum_nonneg
public import Theorems.hex_89.hex_85.Thm_RamanujanNested_altSum_shift_ge_one
public import Theorems.hex_35.hex_71.Thm_RamanujanNested_rollUpNS_succ
public import Theorems.hex_1e.hex_f3.Thm_RamanujanNested_limitValNS_tendsto
public import Theorems.hex_bc.hex_ef.Thm_RamanujanNested_limitValNS_ge_one
section
namespace RamanujanNested
open Finset
open Filter Topology
private theorem stepS_identity {n : ℕ} (N : ℝ) (d : ℕ) :
    truncRadicalNS n N (d + 1) =
      ((-1 : ℝ) ^ n + altSum n N * truncRadicalNS n (N + 1) d) ^ (1 / (n : ℝ)) := by
  have hshift : (fun k => altCoeffR n N (k + 1)) = altCoeffR n (N + 1) := by
    funext k; unfold altCoeffR; congr 1; push_cast; ring
  have ha1_eq : altCoeffR n N 1 = altSum n N := by
    unfold altCoeffR; congr 1; push_cast; ring
  unfold truncRadicalNS
  rw [rollUpNS_succ, ha1_eq, hshift]
private theorem tendsto_succ_atTopS : Tendsto (fun d : ℕ => d + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
end RamanujanNested
end

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    limitValNS n N = ((-1 : ℝ) ^ n + altSum n N * limitValNS n (N + 1)) ^ (1 / (n : ℝ)) := by
  have hN1 : 2 ≤ N + 1 := by linarith
  have hy0_pos : (0 : ℝ) < (-1 : ℝ) ^ n + altSum n N * limitValNS n (N + 1) := by
    have hk := altSum_shift_ge_one hn hN
    have hL1 := limitValNS_ge_one hn hN1
    have hanneg : 0 ≤ altSum n N := altSum_nonneg (by linarith : (1 : ℝ) ≤ N)
    have hmul : altSum n N * 1 ≤ altSum n N * limitValNS n (N + 1) :=
      mul_le_mul_of_nonneg_left hL1 hanneg
    nlinarith [hmul, hk]
  have hshift_tendsto : Tendsto (fun d => truncRadicalNS n N (d + 1)) atTop (𝓝 (limitValNS n N)) :=
    (limitValNS_tendsto hn hN).comp tendsto_succ_atTopS
  have heq : (fun d => truncRadicalNS n N (d + 1)) =
      (fun d => ((-1 : ℝ) ^ n + altSum n N * truncRadicalNS n (N + 1) d) ^ (1 / (n : ℝ))) := by
    funext d; exact stepS_identity N d
  rw [heq] at hshift_tendsto
  have haff : ContinuousAt (fun x : ℝ => (-1 : ℝ) ^ n + altSum n N * x) (limitValNS n (N + 1)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
  have hcontAt : ContinuousAt
      (fun x : ℝ => ((-1 : ℝ) ^ n + altSum n N * x) ^ (1 / (n : ℝ))) (limitValNS n (N + 1)) :=
    haff.rpow_const (Or.inl (ne_of_gt hy0_pos))
  have hL4 : Tendsto (fun d => ((-1 : ℝ) ^ n + altSum n N * truncRadicalNS n (N + 1) d) ^
      (1 / (n : ℝ))) atTop
      (𝓝 (((-1 : ℝ) ^ n + altSum n N * limitValNS n (N + 1)) ^ (1 / (n : ℝ)))) :=
    hcontAt.tendsto.comp (limitValNS_tendsto hn hN1)
  exact tendsto_nhds_unique hshift_tendsto hL4
end RamanujanNested
