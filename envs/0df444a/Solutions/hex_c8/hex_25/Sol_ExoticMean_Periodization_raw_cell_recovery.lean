-- Prove2me | solution 1 for ExoticMean.Periodization.raw_cell_recovery
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:59.287935+00:00
-- url     : https://prove2.me/submissions/12c5e4c8-b838-4778-a0ca-c2f9b857dff1

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (f : ℝ → ℝ) (hf : Function.Periodic f 1) (r : ℝ) :
    raw ((Ioc (0 : ℝ) 1).indicator f) r = f r := by
  obtain ⟨k, hk, huniq⟩ := existsUnique_add_zsmul_mem_Ioc (by norm_num : (0 : ℝ) < 1) r 0
  have hk' : r + (k : ℝ) ∈ Ioc (0 : ℝ) 1 := by simpa using hk
  unfold raw
  rw [tsum_eq_single k]
  · rw [indicator_of_mem hk']
    simpa using hf.int_mul k r
  · intro j hj
    apply indicator_of_notMem
    intro hjmem
    exact hj (huniq j (by simpa using hjmem))
end ExoticMean.Periodization
