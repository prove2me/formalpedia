-- Prove2me | solution 1 for GlobalTheory.RegularisedMaxTwo.regMaxTwo_monotone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:11.45145+00:00
-- url     : https://prove2.me/submissions/b7df9ae1-59e3-4714-b22b-bafcb8c23606

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_RegularisedMaxTwo_smoothAbs_lip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.RegularisedMaxTwo
open ReciprocityTheory.L2DbarEstimates.Y
noncomputable section
namespace GlobalTheory.RegularisedMaxTwo
theorem _root_.solution {η : ℝ} (hη : 0 < η) : Monotone (regMaxTwo η) := by
  intro p q hpq
  have h1 : p.1 ≤ q.1 := hpq.1
  have h2 : p.2 ≤ q.2 := hpq.2
  have L := (abs_le.mp (smoothAbs_lip hη (q.1 - q.2) (p.1 - p.2))).1
  have : |q.1 - q.2 - (p.1 - p.2)| ≤ (q.1 - p.1) + (q.2 - p.2) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [regMaxTwo]
  linarith
end GlobalTheory.RegularisedMaxTwo
