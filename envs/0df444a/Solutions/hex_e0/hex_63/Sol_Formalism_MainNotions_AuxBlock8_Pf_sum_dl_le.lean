-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.sum_dl_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:10.578779+00:00
-- url     : https://prove2.me/submissions/359f7735-24b3-434e-9472-0b74141cf240

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_16.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_logb_facts
import Theorems.hex_f6.hex_8d.Thm_Formalism_MainNotions_AuxBlock8_Pf_card_reps_mul_nP_le
import Theorems.hex_ec.hex_88.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_Nv
import Theorems.hex_9a.hex_8a.Thm_Formalism_MainNotions_AuxBlock8_Pf_card_TT_le_f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (p : ℕ) (hp : p.Prime) :
    ∑ t0 ∈ reps X p, dl X K p t0 ≤ 2 * K.dl1 * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a +
      4 * K.dl2 * (D.R.f : ℝ) * Real.logb p L.sc.a ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, -, -⟩ := hK
  obtain ⟨hl0, hl20, hl2⟩ := logb_facts L.sc p hp
  have hR := card_reps_mul_nP_le X p
  have hN := sum_Nv X p
  have hT := card_TT_le_f D
  have hsum : ∑ t0 ∈ reps X p, dl X K p t0 =
      K.dl1 * Nm D ^ 2 * Real.logb p (2 * L.sc.a) * (((reps X p).card : ℝ) * (nP D p : ℝ)) +
      K.dl2 * Real.logb p (2 * L.sc.a) ^ 2 * ∑ t0 ∈ reps X p, (Nv X p t0 : ℝ) := by
    unfold dl
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl (fun _ _ => by ring)
  have c0 : 0 ≤ K.dl1 * Nm D ^ 2 := mul_nonneg h1 (sq_nonneg _)
  have t1 : K.dl1 * Nm D ^ 2 * Real.logb p (2 * L.sc.a) * (((reps X p).card : ℝ) * (nP D p : ℝ)) ≤
      K.dl1 * Nm D ^ 2 * (2 * Real.logb p L.sc.a) * (D.R.f : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hl2 c0) hR (by positivity) (mul_nonneg c0 (by linarith))
  have hB2 : Real.logb p (2 * L.sc.a) ^ 2 ≤ (2 * Real.logb p L.sc.a) ^ 2 := by nlinarith
  have t2 : K.dl2 * Real.logb p (2 * L.sc.a) ^ 2 * ∑ t0 ∈ reps X p, (Nv X p t0 : ℝ) ≤
      K.dl2 * (2 * Real.logb p L.sc.a) ^ 2 * (D.R.f : ℝ) := by
    rw [hN]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB2 h2) hT (by positivity) (mul_nonneg h2 (sq_nonneg _))
  rw [hsum]
  nlinarith [t1, t2]
end Formalism.MainNotions.AuxBlock8.Pf
