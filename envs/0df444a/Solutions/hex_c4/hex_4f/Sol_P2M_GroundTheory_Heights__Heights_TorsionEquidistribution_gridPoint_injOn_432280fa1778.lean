-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_injOn_432280fa1778
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:58.843717+00:00
-- url     : https://prove2.me/submissions/6264fc42-c7e0-4f3f-b2d1-4814e772eebd

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution
namespace GroundTheory.Heights₂.Heights.TorsionEquidistribution
theorem _root_.solution {n m : ℕ} (hm : 0 < m) {W : Fin n → Finset ℤ}
    (hW : ∀ i, ∀ a ∈ W i, ∀ b ∈ W i, |a - b| < m) :
    InjOn (gridPoint n m) (Fintype.piFinset W : Set (Fin n → ℤ)) := by
  intro j hj j' hj' h
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  funext i
  have hji := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hj) i
  have hji' := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hj') i
  have h1 := congrFun h i
  simp only [gridPoint] at h1
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨q, hq⟩ := h1
  have hq' : ((j i - j' i : ℤ) : ℝ) = ((q * m : ℤ) : ℝ) := by
    rw [zsmul_eq_mul, mul_one, div_sub_div_same, eq_div_iff hm'.ne'] at hq
    push_cast; linarith
  have hint : j i - j' i = q * m := by exact_mod_cast hq'
  have hlt := hW i _ hji _ hji'
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [hint, abs_mul, abs_of_pos hmz] at hlt
  have hq1 : |q| < 1 := by nlinarith
  have hq0 : q = 0 := Int.abs_lt_one_iff.1 hq1
  rw [hq0, zero_mul, sub_eq_zero] at hint
  exact hint
end GroundTheory.Heights₂.Heights.TorsionEquidistribution
