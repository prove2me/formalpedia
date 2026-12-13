-- Prove2me | solution 1 for RSSD.RLN.V_line
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:12.486982+00:00
-- url     : https://prove2.me/submissions/a589fb35-cb46-44b2-a9a0-c3bdbee53f8f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
import Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
import Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_5b.hex_8d.Thm_RoughSurfaceScattering_helmholtz_descent_harmonic
import Theorems.hex_a1.hex_11.Thm_RoughSurfaceScattering_harmonic_gradient_estimate_C_R3
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_31.hex_cf.Thm_RoughSurfaceScattering_uprc_rep_every_height
import Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation
import Theorems.hex_53.hex_e2.Thm_RoughSurfaceScattering_helmholtz_gradient_estimate
import Theorems.hex_ed.hex_14.Thm_RoughSurfaceScattering_dirichlet_slab_bound
import Definitions.hex_6d.hex_71.Def_RSSD_core
import Theorems.hex_a3.hex_97.Thm_RSSD_RLN_V_ptb

namespace RSSD








section

open MeasureTheory Filter Topology
open RoughSurfaceScattering ComplexConjugate

attribute [local instance] instNACG_CLM2R5

namespace RLM

lemma ind_int (A : ℝ) : Integrable ((Set.Icc (-A) A).indicator (fun _ => (1:ℝ))) volume :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

lemma ind_integral (A : ℝ) (hA : 0 ≤ A) :
    ∫ t, (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t = 2 * A := by
  rw [integral_indicator measurableSet_Icc]
  simp; rw [max_eq_left (by linarith)]; ring



















end RLM

end





















section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2n

namespace RLN

attribute [local instance] instBS2n











lemma kp_shift (u u' r : ℝ) (hr : 0 ≤ r) (h : |u - u'| ≤ r) :
    RLG.kp u ≤ (1 + r) ^ (3/2:ℝ) * RLG.kp u' := by
  unfold RLG.kp
  have h1 : 1 + |u'| ≤ (1 + |u|) * (1 + r) := by
    have : |u'| ≤ |u| + r := by
      have := abs_sub_abs_le_abs_sub u' u; rw [abs_sub_comm] at this; linarith
    nlinarith [abs_nonneg u]
  have hp : 0 < 1 + |u| := by positivity
  calc (1 + |u|) ^ (-(3/2:ℝ)) = (1 + r) ^ (3/2:ℝ) * ((1 + |u|) * (1 + r)) ^ (-(3/2:ℝ)) := by
        rw [Real.mul_rpow hp.le (by positivity), ← mul_assoc, mul_comm ((1 + r) ^ _), mul_assoc,
          ← Real.rpow_add (by positivity)]
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num))
        (by positivity)











end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate


namespace RLN

attribute [local instance] instNACG_CLM2n3






lemma ker_line (A : ℝ) (hA : 0 ≤ A) (c : ℝ → ℂ) (M : ℝ)
    (hcs : ∀ s, ‖c s‖ ≤ M * (Icc (-A) A).indicator (fun _ => (1:ℝ)) s) (t : ℝ) :
    ∫ s, RLG.kp (t - s) * ‖c s‖ ≤ (M * (1 + A) ^ (3/2:ℝ) * (2 * A)) * (1 + |t|) ^ (-(3/2:ℝ)) := by
  have M0 : 0 ≤ M := by
    by_contra hM; push Not at hM
    have := (norm_nonneg _).trans (hcs 0)
    have : (Icc (-A) A).indicator (fun _ => (1:ℝ)) 0 = 1 := indicator_of_mem (show (0:ℝ) ∈ Icc (-A) A from ⟨by linarith, hA⟩) _
    nlinarith
  have b : ∀ s, RLG.kp (t - s) * ‖c s‖ ≤
      (M * (1 + A) ^ (3/2:ℝ) * RLG.kp t) * (Icc (-A) A).indicator (fun _ => (1:ℝ)) s := fun s => by
    by_cases hs : s ∈ Icc (-A) A
    · have k1 := kp_shift (t - s) t A hA (by rw [sub_sub_cancel_left, abs_neg, abs_le]; exact ⟨hs.1, hs.2⟩)
      have hc := hcs s; rw [indicator_of_mem hs, mul_one] at hc ⊢
      have : 0 ≤ RLG.kp (t - s) := by unfold RLG.kp; positivity
      calc _ ≤ ((1 + A) ^ (3/2:ℝ) * RLG.kp t) * M := mul_le_mul k1 hc (norm_nonneg _) (by unfold RLG.kp; positivity)
        _ = _ := by ring
    · have hc := hcs s; rw [indicator_of_notMem hs, mul_zero] at hc ⊢
      rw [norm_le_zero_iff.mp hc, norm_zero, mul_zero]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun s => by unfold RLG.kp; positivity)
    ((RLM.ind_int A).const_mul _) (Eventually.of_forall b)).trans (le_of_eq ?_)
  rw [integral_const_mul, RLM.ind_integral A hA]; unfold RLG.kp; ring

theorem V_line (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 H : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < H)
    (A : ℝ) (hA : 0 ≤ A) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ s, ‖φ s‖ ≤ M) :
    ∃ D, 0 ≤ D ∧ ∀ t : ℝ,
      ‖V k c0 f ((Icc (-A) A).indicator φ) (pt t H)‖ ≤ D * (1 + |t|) ^ (-(3/2:ℝ)) ∧
      (∀ e : R2, ‖e‖ ≤ 1 → ‖fderiv ℝ (V k c0 f ((Icc (-A) A).indicator φ)) (pt t H) e‖ ≤
        D * (1 + |t|) ^ (-(3/2:ℝ))) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set c := (Icc (-A) A).indicator φ with hcdef
  have hc : AEStronglyMeasurable c volume := hφ.indicator measurableSet_Icc
  have hcs : ∀ s, ‖c s‖ ≤ M * (Icc (-A) A).indicator (fun _ => (1:ℝ)) s := fun s => by
    by_cases hs : s ∈ Icc (-A) A
    · rw [hcdef, indicator_of_mem hs, indicator_of_mem hs, mul_one]; exact hM s
    · rw [hcdef, indicator_of_notMem hs, indicator_of_notMem hs, norm_zero, mul_zero]
  have hMc : ∀ s, ‖c s‖ ≤ M := fun s => (hcs s).trans (by
    have : (Icc (-A) A).indicator (fun _ => (1:ℝ)) s ≤ 1 := by
      by_cases hs : s ∈ Icc (-A) A <;> simp [hs]
    nlinarith)
  obtain ⟨CK, hCK, hK⟩ := V_ptb k hk f hf lo hi c0 H hlo hhi hc0 ha
  set B := M * (1 + A) ^ (3/2:ℝ) * (2 * A)
  have hB : 0 ≤ B := by positivity
  refine ⟨CK * B, by positivity, fun t => ?_⟩
  obtain ⟨h1, h2⟩ := hK c hc M hMc (pt t H) (by simp [pt])
  have kl := ker_line A hA c M hcs t
  rw [show (pt t H : R2) 0 = t by simp [pt]] at h1 h2
  refine ⟨h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left kl hCK), fun e he => ?_⟩
  refine (h2 e).trans ?_
  have : 0 ≤ ∫ s, RLG.kp (t - s) * ‖c s‖ := integral_nonneg fun s => by unfold RLG.kp; positivity
  calc CK * ‖e‖ * ∫ s, RLG.kp (t - s) * ‖c s‖ ≤ CK * 1 * (B * (1 + |t|) ^ (-(3/2:ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he hCK) kl this (by positivity)
    _ = _ := by ring


end RLN

end













end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLN.V_line := @RSSD.RLN.V_line
