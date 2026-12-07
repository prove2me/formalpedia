-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.reflected_zero_root_agreement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:48:33.835022+00:00
-- url     : https://prove2.me/submissions/7600b6b8-2d00-4b66-8262-8c04b896abb1

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows IsScaleFunction)



theorem solution
    (T : Mechanism.Parameters) (hk : T.killing = 0) (hg : MechanismGrows T)
    (ψ : ℝ → ℝ) (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T θ.toNNReal)
    (hroot : PhiIsLargestRoot ψ 0) :
    ∃ r : Time, Progeny.rightmostRoot (Mechanism.psi T) = (r : Mass) ∧
      Phi ψ 0 = (r : ℝ) ∧ ∀ θ : ℝ, (r : ℝ) < θ → 0 < ψ θ := by
  obtain ⟨r,hzero,hMass,hpos⟩ := Grey.largest_mechanism_root_exists_and_tail_positive T hk hg
  have hr : ψ (r : ℝ) = 0 := by
    rw [hψ _ r.coe_nonneg,Real.toNNReal_coe]
    exact hzero
  have hLe : (r : ℝ) ≤ Phi ψ 0 := hroot.2.2 _ ⟨r.coe_nonneg,hr⟩
  have hpos' (θ : ℝ) (hθ : (r : ℝ) < θ) : 0 < ψ θ := by
    have hθ0 := r.coe_nonneg.trans hθ.le
    rw [hψ θ hθ0]
    apply hpos
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hθ0]
    exact hθ
  exact ⟨r,hMass,le_antisymm (le_of_not_gt fun h => (hpos' _ h).ne' hroot.2.1.2) hLe,hpos'⟩

