-- Prove2me | solution 1 for GlobalTheory.RunJoin.InhAll.DF_twoW_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:10:49.826705+00:00
-- url     : https://prove2.me/submissions/35e33bb3-56ba-416c-a281-6571e6d9656b

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_4b.hex_b8.Thm_GlobalTheory_RunJoin_InhAll_DF_twoW
import Theorems.hex_80.hex_9d.Thm_GlobalTheory_RunJoin_InhAll_sig_add
import Theorems.hex_e0.hex_2d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_sA_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunJoin GlobalTheory.RunJoin.InhAll
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh
open GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {j : ℕ}
namespace GlobalTheory.RunJoin.InhAll
theorem _root_.solution (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {l l' g n : ℕ} (hn : Even n) (hl : l' ≤ l) :
    (DF (twoW D j l l' g n hn) : ℝ) ≤ (D.R.f : ℝ) * D.R.r * ((l : ℝ) + D.R.r * g) := by
  rw [DF_twoW]
  have hpq : ((D.R.sigW j).1 : ℝ) + (D.R.sigW j).2 = D.R.r := by exact_mod_cast sig_add h1 h2
  have a1 := sA_le (D.R.sigW j).1 l g
  have a2 := sA_le (D.R.sigW j).2 l' g
  have hl' : (l' : ℝ) ≤ l := by exact_mod_cast hl
  have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ (D.R.sigW j).1 := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (D.R.sigW j).2 := Nat.cast_nonneg _
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  rw [← hpq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hf
  nlinarith [mul_le_mul_of_nonneg_left hl' hq, mul_nonneg (mul_nonneg hp hq) hg]
end GlobalTheory.RunJoin.InhAll
