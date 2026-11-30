-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.fillG_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:15:04.868361+00:00
-- url     : https://prove2.me/submissions/6be66057-c69b-4ae2-81ab-398592c69738

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Theorems.hex_6c.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_fill_ge
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (b : HH D → ℤ) (hb : ∀ t ∈ D.host.TT, L.sc.b' ≤ (b t : ℝ)) (j : ℕ)
    (hj : j ∈ SizeData₂.lifts D) (z : Bool × HH D) : L.sc.w'' D.R.n - L.Sc ≤ fillG X b j z := by
  have hf := fill_ge X b hb j z
  unfold SizeData₂.lifts at hj
  have hj' := Finset.mem_Icc.mp hj
  have hjm : (j : ℝ) ≤ D.R.m := by exact_mod_cast hj'.2
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj'.1
  have ht0 : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have hk : (5 : ℝ) ≤ (D.R.k : ℝ) := by
    have h1 := D.R.m_add_three_le_k
    have h2 := D.R.two_le_m
    have h3 : 5 ≤ D.R.k := by omega
    exact_mod_cast h3
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hD := P.Del_ge.2.2.2
  have hNr : ((D.R.N D.R.m : ℕ) : ℝ) = D.R.k + D.R.m * (D.R.t + 1) := by
    unfold Ranks.N
    push_cast <;> ring
  have hm10 : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 10 := one_le_pow₀ (by linarith)
  have hN0 : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) := Nat.cast_nonneg _
  have hNle : (D.R.N D.R.m : ℝ) ≤ D.s.Del := by
    nlinarith [mul_le_mul_of_nonneg_left hm10 hN0]
  have hDel0 : (0 : ℝ) ≤ D.s.Del := by linarith
  have hSc := L.Sc_eq
  have hka : kaJ D j ≤ L.Sc := by
    unfold kaJ
    rw [hSc]
    nlinarith [mul_le_mul_of_nonneg_right hjm (by linarith : (0 : ℝ) ≤ D.R.t + 1),
      mul_le_mul_of_nonneg_right hk hDel0]
  unfold fillG
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
