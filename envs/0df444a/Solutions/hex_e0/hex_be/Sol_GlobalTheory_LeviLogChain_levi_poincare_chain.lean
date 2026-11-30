-- Prove2me | solution 1 for GlobalTheory.LeviLogChain.levi_poincare_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:00.619383+00:00
-- url     : https://prove2.me/submissions/ab21bfd7-a54b-4361-a334-fb7994864e96

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
import Theorems.hex_0d.hex_97.Thm_GlobalTheory_LeviLogChain_levi_add_of
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_LeviLogChain_levi_const_mul_of
import Theorems.hex_9f.hex_f7.Thm_GlobalTheory_LeviLogChain_levi_sum_of
import Theorems.hex_f0.hex_31.Thm_GlobalTheory_LeviLogChain_levi_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LeviLogChain
variable {e : ℕ}
namespace GlobalTheory.LeviLogChain
theorem _root_.solution : ∀ {e m : ℕ} (k : (Fin e → ℂ) → ℝ) (r : Fin m → (Fin e → ℂ) → ℝ) (c : ℝ)
    (z w : Fin e → ℂ), ContDiffAt ℝ 2 k z → (∀ i, ContDiffAt ℝ 2 (r i) z) → (∀ i, 0 < r i z) →
    2 / Real.pi * levi (fun y => k y + -(c / 2) * ∑ i, Real.log (r i y)) z w =
      2 / Real.pi * levi k z w + c * ∑ i, (1 / Real.pi * ((fderiv ℝ (r i) z w ^ 2 +
        fderiv ℝ (r i) z (Complex.I • w) ^ 2) / 4) / r i z ^ 2 - 1 / Real.pi * levi (r i) z w / r i z) := by
  intro e m k r c z w hk hr hpos
  have hlog : ∀ i, ContDiffAt ℝ 2 (fun y => Real.log (r i y)) z :=
    fun i => (hr i).log (hpos i).ne'
  have hS := levi_sum_of (fun i y => Real.log (r i y)) hlog w Finset.univ
  rw [levi_add_of hk (contDiffAt_const.mul hS.1) w, levi_const_mul_of _ hS.1 w, hS.2]
  simp only [levi_log (hr _) (hpos _) w]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
end GlobalTheory.LeviLogChain
