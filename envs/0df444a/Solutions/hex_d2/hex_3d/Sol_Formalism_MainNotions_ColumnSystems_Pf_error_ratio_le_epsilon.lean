-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.error_ratio_le_epsilon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:55.569837+00:00
-- url     : https://prove2.me/submissions/3afe8a63-3e95-4a97-9d70-7738138326a0

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {p k N1 La Q c a b' CE1 CE2 : ℝ} (hk : 1 ≤ k) (hp : k ^ 2 ≤ p) (hN1 : 1 ≤ N1) (hLa : 1 ≤ La)
    (hQ : 1 ≤ Q) (_hc : 0 ≤ c) (hb : 0 < b') (hab : k * b' ≤ a) (hHc : k ^ 3 * Q ^ 2 * c ≤ b')
    (hHb : k ^ 3 * Q ≤ b') (h1 : 0 ≤ CE1) (h2 : 0 ≤ CE2) (hk2 : 4 * CE1 + CE2 + 1 ≤ k) :
    errorTermBound CE1 CE2 p k N1 Q c a b' La / a + Q / a ≤ N1 * La / k := by
  have hk0 : 0 < k := by linarith
  have hkne : k ≠ 0 := hk0.ne'
  have hksq : 0 < k ^ 2 := pow_pos hk0 2
  have hkp : k ≤ p := by nlinarith
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := lt_of_lt_of_le (mul_pos hk0 hb) hab
  have hLa0 : 0 ≤ La := by linarith
  have hN10 : 0 ≤ N1 := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hNL : 1 ≤ N1 * La := by nlinarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = N1 * La / k ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact div_nonneg (by linarith) hksq.le
  have hAk : A * k ^ 2 = N1 * La := by rw [hA]; field_simp
  have hAk' : a * A * k ^ 2 = a * (N1 * La) := by rw [mul_assoc, hAk]
  have haA : 0 ≤ a * A := mul_nonneg ha.le hA0
  have hNLa : a * 1 ≤ a * (N1 * La) := mul_le_mul_of_nonneg_left hNL ha.le
  have hAk1 : b' ≤ a * A * k := by
    have h : k * b' ≤ k * (a * A * k) := by linarith
    exact le_of_mul_le_mul_left h hk0
  have t1 : a / p ^ 2 ≤ a * A := by
    rw [div_le_iff₀ (pow_pos hp0 2)]
    have hkp2 : k ^ 2 ≤ p ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hkp2 haA]
  have t2 : b' / p ≤ a * A := by
    rw [div_le_iff₀ hp0]
    nlinarith [mul_le_mul_of_nonneg_left hkp haA]
  have t3 : La * N1 * a / (p * k) ≤ a * A := by
    rw [div_le_iff₀ (mul_pos hp0 hk0)]
    have hkk : k * k ≤ p * k := mul_le_mul_of_nonneg_right hkp hk0.le
    nlinarith [mul_le_mul_of_nonneg_left hkk haA]
  have t4 : La * b' / k ≤ a * A := by
    rw [div_le_iff₀ hk0]
    have h4a : La * (k * b') ≤ La * a := mul_le_mul_of_nonneg_left hab hLa0
    have h4b : La * a * 1 ≤ La * a * N1 := mul_le_mul_of_nonneg_left hN1 (mul_nonneg hLa0 ha.le)
    have h : k * (La * b') ≤ k * (a * A * k) := by nlinarith
    exact le_of_mul_le_mul_left h hk0
  have t5 : k ^ 2 * N1 * Q ^ 2 * c ≤ a * A := by
    have h5a : k ^ 3 * Q ^ 2 * c * k ≤ b' * k := mul_le_mul_of_nonneg_right hHc hk0.le
    have h5b : a * 1 ≤ a * La := mul_le_mul_of_nonneg_left hLa ha.le
    have h5c : N1 * (k ^ 3 * Q ^ 2 * c * k) ≤ N1 * (a * La) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hN10
    have h : k ^ 2 * (k ^ 2 * N1 * Q ^ 2 * c) ≤ k ^ 2 * (a * A) := by nlinarith
    exact le_of_mul_le_mul_left h hksq
  have t6 : Q ≤ a * A := by
    have h6a : k * (k ^ 3 * Q) ≤ k * b' := mul_le_mul_of_nonneg_left hHb hk0.le
    have hk2ge : 1 ≤ k ^ 2 := by nlinarith
    have h6b : k ^ 2 * 1 ≤ k ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_left hk2ge hksq.le
    have h6c : Q * k ^ 2 ≤ Q * (k ^ 2 * k ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hQ0
    have h : k ^ 2 * Q ≤ k ^ 2 * (a * A) := by nlinarith
    exact le_of_mul_le_mul_left h hksq
  rw [← add_div, div_le_iff₀ ha]
  unfold errorTermBound
  have s1 : CE1 * (a / p ^ 2 + b' / p + La * N1 * a / (p * k) + La * b' / k) ≤ CE1 * (4 * (a * A)) :=
    mul_le_mul_of_nonneg_left (by linarith) h1
  have s2 : CE2 * (k ^ 2 * N1 * Q ^ 2 * c) ≤ CE2 * (a * A) := mul_le_mul_of_nonneg_left t5 h2
  have s3 : (4 * CE1 + CE2 + 1) * (a * A) ≤ k * (a * A) := mul_le_mul_of_nonneg_right hk2 haA
  have s4 : k * (a * A) = N1 * La / k * a := by rw [hA]; field_simp; try ring
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
