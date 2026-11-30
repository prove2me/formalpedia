-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_lamSH_strictAnti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:53:02.50446+00:00
-- url     : https://prove2.me/submissions/69da0919-f00e-4fa0-a8e0-7a63ed8becbc

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_ac.hex_6a.Thm_Formalism_MainNotions_S_Inh_amp_lamS_lo
import Theorems.hex_2c.hex_12.Thm_Formalism_MainNotions_S_Inh_amp_lamS_hi
import Theorems.hex_b3.hex_cb.Thm_Formalism_MainNotions_S_Inh_amp_b_lt
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.S.Inh
section
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
private theorem strictAnti_of_succ_lt' (n : ℕ) (f : Fin n → ℝ)
    (hf : ∀ (i : ℕ) (h : i + 1 < n), f ⟨i + 1, h⟩ < f ⟨i, by omega⟩) : StrictAnti f := by
  intro a b hab
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have hab' : a < b := hab
  clear hab
  induction b with
  | zero => omega
  | succ b ih =>
    rcases (show a < b ∨ a = b by omega) with h | h
    · exact lt_trans (hf b hb) (ih (by omega) h)
    · have e : (⟨a, ha⟩ : Fin n) = ⟨b, by omega⟩ := Fin.ext h
      rw [e]
      exact hf b hb
private theorem strictAnti_lamS (R : Ranks) (P : HCParam R) : StrictAnti (lamS R P) := by
  have hr : R.r = R.k + R.m - 1 := rfl
  have hk := R.m_add_three_le_k
  have hm := R.two_le_m
  apply strictAnti_of_succ_lt'
  intro i hi
  by_cases h1 : i + 1 < R.k - 1
  · rw [amp_lamS_lo R P ⟨i + 1, hi⟩ h1, amp_lamS_lo R P ⟨i, by omega⟩ (show i < R.k - 1 by omega)]
    have key : P.v ⟨i + 1, h1⟩ < P.v ⟨i, by omega⟩ :=
      lt_trans (P.u_gt_v ⟨i + 1, h1⟩) (P.v_gt_u ⟨i, by omega⟩)
    exact_mod_cast key
  · by_cases h2 : i < R.k - 1
    · rw [amp_lamS_hi R P ⟨i + 1, hi⟩ h1 (show i + 1 - (R.k - 1) < R.m by omega),
        amp_lamS_lo R P ⟨i, by omega⟩ h2]
      have e1 : P.b ⟨i + 1 - (R.k - 1), by omega⟩ = P.b ⟨0, by omega⟩ :=
        congrArg P.b (Fin.ext (show i + 1 - (R.k - 1) = 0 by omega))
      have e2 : P.u ⟨i + 1, by omega⟩ = P.u ⟨R.k - 1, by omega⟩ :=
        congrArg P.u (Fin.ext (show i + 1 = R.k - 1 by omega))
      have k1 := P.u_last_gt (by omega) (by omega)
      have k2' : P.u ⟨i + 1, by omega⟩ < P.v ⟨i, h2⟩ := P.v_gt_u ⟨i, h2⟩
      rw [e2] at k2'
      have key : -P.b ⟨i + 1 - (R.k - 1), by omega⟩ < P.v ⟨i, h2⟩ := by
        rw [e1]
        exact lt_trans k1 k2'
      exact_mod_cast key
    · rw [amp_lamS_hi R P ⟨i + 1, hi⟩ h1 (show i + 1 - (R.k - 1) < R.m by omega),
        amp_lamS_hi R P ⟨i, by omega⟩ h2 (show i - (R.k - 1) < R.m by omega)]
      have e1 : P.b ⟨i + 1 - (R.k - 1), by omega⟩ = P.b ⟨i - (R.k - 1) + 1, by omega⟩ :=
        congrArg P.b (Fin.ext (show i + 1 - (R.k - 1) = i - (R.k - 1) + 1 by omega))
      have key := amp_b_lt R P (i - (R.k - 1)) (by omega)
      rw [← e1] at key
      exact_mod_cast neg_lt_neg key
end
end Formalism.MainNotions.S.Inh
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (R : Ranks) (P : HCParam R) : StrictAnti (lamSH R P) := by
  intro a b hab
  exact strictAnti_lamS R P (show Fin.cast (dimS_eq R) a < Fin.cast (dimS_eq R) b from hab)
end Formalism.MainNotions.S.Inh
