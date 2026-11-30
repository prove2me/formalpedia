-- Prove2me | solution 1 for ExoticMean.Periodization.periodize_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:57.662338+00:00
-- url     : https://prove2.me/submissions/34d7c12e-590c-4069-a2ed-aafff41f554a

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_6a.hex_59.Thm_ExoticMean_Periodization_TestFunction_periodize_ae

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (f g : TestFunction) (c : ℝ)
    (heq : f.val =ᵐ[volume] fun r => c * g.val r) :
    periodize f = c • periodize g := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [f.periodize_ae, g.periodize_ae,
    Lp.coeFn_smul c (periodize g).val, ae_shifts heq] with r hf hg hs he
  change (periodize f).val r = (c • (periodize g).val) r
  simp only [Pi.smul_apply] at hs
  rw [hf, hs, hg]
  unfold raw
  rw [tsum_congr he, tsum_mul_left]
  rfl
end ExoticMean.Periodization
