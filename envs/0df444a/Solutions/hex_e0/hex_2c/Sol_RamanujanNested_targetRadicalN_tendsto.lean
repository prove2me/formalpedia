-- Prove2me | solution 1 for RamanujanNested.targetRadicalN_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:08:24.721823+00:00
-- url     : https://prove2.me/submissions/ee8c8542-6def-4282-8855-a53a88c2933a

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
public import Theorems.hex_df.hex_a8.Thm_RamanujanNested_targetCoeffN_nonneg
public import Theorems.hex_a6.hex_1a.Thm_RamanujanNested_targetRadicalN_bounded
public import Theorems.hex_81.hex_56.Thm_RamanujanNested_targetRadicalN_gap_geometric
public import Theorems.hex_8b.hex_08.Thm_RamanujanNested_targetCoeffN_ratio_lt_one

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) :
    Filter.Tendsto (fun d => rollUpN n (fun _ => targetCoeffN n t) T d) Filter.atTop (nhds t) := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hratio_nonneg : 0 ≤ targetCoeffN n t / t ^ (n - 1) :=
    div_nonneg (targetCoeffN_nonneg ht) (le_of_lt (pow_pos htpos (n - 1)))
  have hratio_lt1 : targetCoeffN n t / t ^ (n - 1) < 1 := targetCoeffN_ratio_lt_one hn ht
  have hgeom : Filter.Tendsto (fun d : ℕ => (targetCoeffN n t / t ^ (n - 1)) ^ d * (t - T))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun d : ℕ => (targetCoeffN n t / t ^ (n - 1)) ^ d)
        Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1
    simpa using h0.mul_const (t - T)
  have hbound := targetRadicalN_gap_geometric hn ht hT0 hTt
  have hlo : ∀ d, (0:ℝ) ≤ t - rollUpN n (fun _ => targetCoeffN n t) T d := fun d => by
    have := (targetRadicalN_bounded hn ht hT0 hTt d).2
    linarith
  have hsqueeze : Filter.Tendsto (fun d => t - rollUpN n (fun _ => targetCoeffN n t) T d)
      Filter.atTop (nhds 0) := squeeze_zero hlo hbound hgeom
  have := hsqueeze.const_sub t
  simpa using this
end RamanujanNested
