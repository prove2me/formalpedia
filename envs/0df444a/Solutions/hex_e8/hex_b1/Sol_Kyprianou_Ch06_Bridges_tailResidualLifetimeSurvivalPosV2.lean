-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailResidualLifetimeSurvivalPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:56:21.397994+00:00
-- url     : https://prove2.me/submissions/8aeafe21-3db2-4086-b9fc-9a6b4bb2c73e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch06_Bridges_survivalEventMeasurableV2
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal)
    (s : NNReal) (w : Omega)
    (hsurv : (s : WithTop NNReal) < life w) :
    (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) ≠ 0 ∧
    (s : WithTop NNReal) ≤ life w ∧
    ((life w).untopD 0 : NNReal) ≠ 0 ∨ life w = ⊤ := by
  have hle : (s : WithTop NNReal) ≤ life w := le_of_lt hsurv
  have hlife_ne_bot : life w ≠ ⊥ := by
    have hbot_le : (⊥ : WithTop NNReal) ≤ (s : WithTop NNReal) := bot_le
    have hbot_lt : (⊥ : WithTop NNReal) < life w := lt_of_le_of_lt hbot_le hsurv
    exact ne_of_gt hbot_lt
  by_cases hTop : life w = ⊤
  · have hD : life w = ⊤ := hTop
    have hDr : ((life w).untopD 0 : NNReal) ≠ 0 ∨ life w = ⊤ := Or.inr hD
    have hDr' : ((life w).untopD 0 : NNReal) ≠ 0 ∨ life w = ⊤ := hDr
    exact Or.inr hD
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hTop
    have hcoe : life w = ((a : NNReal) : WithTop NNReal) := ha.symm
    have huntop : (life w).untopD 0 = a := by
      rw [hcoe, WithTop.untopD_coe]
    have hif : (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) =
        (((a - s : NNReal)) : WithTop NNReal) := by
      simp only [hTop, if_false, huntop]
    have hs_lt : (s : WithTop NNReal) < (((a : NNReal)) : WithTop NNReal) := by
      rw [hcoe] at hsurv
      exact hsurv
    have hs_lt_nn : s < a := WithTop.coe_lt_coe.mp hs_lt
    have hsub_pos : (0 : NNReal) < a - s := tsub_pos_of_lt hs_lt_nn
    have hsub_ne : (a - s : NNReal) ≠ 0 := ne_of_gt hsub_pos
    have hne : (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) ≠ 0 := by
      rw [hif]
      exact WithTop.coe_ne_zero.mpr hsub_ne
    have hne' : (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) ≠ 0 := hne
    have h0lt : (0 : NNReal) < a := lt_of_le_of_lt (zero_le : (0 : NNReal) ≤ s) hs_lt_nn
    have ha_ne : a ≠ 0 := ne_of_gt h0lt
    have hlife_pos : ((life w).untopD 0 : NNReal) ≠ 0 := by
      rw [huntop]
      exact ha_ne
    have hlife_pos' : ((life w).untopD 0 : NNReal) ≠ 0 := hlife_pos
    have hleft : (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) ≠ 0 ∧
        (s : WithTop NNReal) ≤ life w ∧ ((life w).untopD 0 : NNReal) ≠ 0 :=
      ⟨hne', hle, hlife_pos'⟩
    exact Or.inl hleft
