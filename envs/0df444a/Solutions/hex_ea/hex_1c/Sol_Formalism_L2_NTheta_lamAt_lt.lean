-- Prove2me | solution 1 for Formalism.L2.NTheta.lamAt_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:26:28.770154+00:00
-- url     : https://prove2.me/submissions/47bb6939-d535-49fe-a4a1-8b215d915220

import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
namespace Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
private theorem lamAt_eq_v_of_lt {R : Ranks} (h : HCParam R) {n : ℕ} (hn : n < R.k - 1) :
    lamAt h n = h.v ⟨n, hn⟩ := by
  unfold lamAt
  rw [dif_pos hn]
private theorem lamAt_eq_neg_b_of_not_lt {R : Ranks} (h : HCParam R) {n : ℕ} (hn : ¬ n < R.k - 1)
    (hm : n - (R.k - 1) < R.m) : lamAt h n = -h.b ⟨n - (R.k - 1), hm⟩ := by
  unfold lamAt
  rw [dif_neg hn, dif_pos hm]
private theorem b_congr {R : Ranks} (h : HCParam R) {i j : ℕ} (hi : i < R.m) (hj : j < R.m) (e : i = j) :
    h.b ⟨i, hi⟩ = h.b ⟨j, hj⟩ := by
  subst e
  rfl
private theorem u_congr {R : Ranks} (h : HCParam R) {i j : ℕ} (hi : i < R.k) (hj : j < R.k) (e : i = j) :
    h.u ⟨i, hi⟩ = h.u ⟨j, hj⟩ := by
  subst e
  rfl
end Formalism.L2.NTheta
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.NTheta
theorem _root_.solution {R : Ranks} (h : HCParam R) (n : ℕ) (hn : n + 1 < R.r) : lamAt h (n + 1) < lamAt h n := by
  have hr : R.r = R.k + R.m - 1 := rfl
  have hk5 := R.m_add_three_le_k
  have hm2 := R.two_le_m
  have hpos : (0 : ℚ) < ((R.t : ℚ) + 3) / 2 := by positivity
  by_cases h1 : n + 1 < R.k - 1
  · have h0 : n < R.k - 1 := by omega
    rw [lamAt_eq_v_of_lt h h1, lamAt_eq_v_of_lt h h0]
    have e1 : h.v ⟨n + 1, h1⟩ < h.u ⟨n + 1, by omega⟩ := h.u_gt_v ⟨n + 1, h1⟩
    have e2 : h.u ⟨n + 1, by omega⟩ < h.v ⟨n, h0⟩ := h.v_gt_u ⟨n, h0⟩
    exact lt_trans e1 e2
  · by_cases h0 : n < R.k - 1
    · have hm : n + 1 - (R.k - 1) < R.m := by omega
      have hmp : 0 < R.m := by omega
      have hkp : 0 < R.k := by omega
      rw [lamAt_eq_neg_b_of_not_lt h h1 hm, lamAt_eq_v_of_lt h h0]
      rw [b_congr h hm hmp (by omega : n + 1 - (R.k - 1) = 0)]
      have e1 : -h.b ⟨0, hmp⟩ < h.u ⟨R.k - 1, by omega⟩ := h.u_last_gt hkp hmp
      have e2 : h.u ⟨n + 1, by omega⟩ < h.v ⟨n, h0⟩ := h.v_gt_u ⟨n, h0⟩
      rw [u_congr h (by omega : n + 1 < R.k) (by omega : R.k - 1 < R.k) (by omega : n + 1 = R.k - 1)] at e2
      exact lt_trans e1 e2
    · have hm1 : n + 1 - (R.k - 1) < R.m := by omega
      have hm0 : n - (R.k - 1) < R.m := by omega
      have hj : n - (R.k - 1) + 1 < R.m := by omega
      rw [lamAt_eq_neg_b_of_not_lt h h1 hm1, lamAt_eq_neg_b_of_not_lt h h0 hm0]
      have g1 : ((R.t : ℚ) + 3) / 2 ≤ h.e ⟨n - (R.k - 1), hm0⟩ - h.b ⟨n - (R.k - 1), hm0⟩ :=
        h.gap_be ⟨n - (R.k - 1), hm0⟩
      have g2 : ((R.t : ℚ) + 3) / 2 ≤ h.b ⟨n - (R.k - 1) + 1, hj⟩ - h.e ⟨n - (R.k - 1), hm0⟩ :=
        h.gap_eb ⟨n - (R.k - 1), hm0⟩ hj
      rw [b_congr h hm1 hj (by omega : n + 1 - (R.k - 1) = n - (R.k - 1) + 1)]
      linarith
end Formalism.L2.NTheta
