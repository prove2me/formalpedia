-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.hormander_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:35:57.303164+00:00
-- url     : https://prove2.me/submissions/2d7de98b-057c-4f8d-ab9b-0ac28d5f2387

import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Theorems.hex_3e.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_val_lh
import Theorems.hex_aa.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_smooth_val
import Theorems.hex_20.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_smoothR_val
import Theorems.hex_bb.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_levi_val
import Theorems.hex_a4.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_db_val
import Theorems.hex_fd.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_extendByZeroOnSubset_apply_coe
import Theorems.hex_bf.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_differentiableOn_extendByZero
import Theorems.hex_f6.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_lintegral_val
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_b5.hex_a1.Thm_ReciprocityTheory_L2DbarEstimates_F_hormander
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_91.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_hormander


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (hU : IsOpen U) (e : V n → ℝ) (he : ContDiffOn ℝ ∞ e U)
    (hel : ∀ y ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => (e w : ℂ)) y ξ).re)
    (hec : ∀ a : ℝ, IsCompact {y | y ∈ U ∧ e y ≤ a})
    (φ : V n → ℝ) (hφ : ContDiffOn ℝ ∞ φ U)
    (hφl : ∀ y ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => (φ w : ℂ)) y ξ).re)
    (F0 : V n → ℂ) (hF0 : ContDiffOn ℝ ∞ F0 U) (h : V n → ℝ≥0∞) (hh : Measurable h)
    (hb : ∀ y ∈ U, ∀ ξ : Fin n → ℂ,
      ENNReal.ofReal (‖∑ j, wdb n j F0 y * (starRingEnd ℂ) (ξ j)‖ ^ 2) ≤
        h y * ENNReal.ofReal (leviV n (fun w => (φ w : ℂ)) y ξ).re) :
    ∃ F : V n → ℂ, DifferentiableOn ℂ F U ∧
      ∫⁻ y in U, ENNReal.ofReal (‖F0 y - F y‖ ^ 2 * Real.exp (-φ y)) ≤
        ∫⁻ y in U, h y * ENNReal.ofReal (Real.exp (-φ y)) := by
  let X : EtaleStein n U :=
    { z := Subtype.val
      isLocalHomeomorph := val_lh hU
      e := fun x => e x.1
      smooth_e := smoothR_val he
      levi_e := fun x ξ => by rw [levi_val hU]; exact hel x.1 x.2 ξ
      isCompact_le := fun a => by
        rw [Subtype.isCompact_iff]
        convert hec a using 1
        ext y
        simp [and_comm] }
  obtain ⟨F, hFh, hFi⟩ := ReciprocityTheory.L2DbarEstimates.hormander n U X (fun x => φ x.1) (fun x => F0 x.1)
    (fun x => h x.1) (smoothR_val hφ) (fun x ξ => by rw [levi_val hU]; exact hφl x.1 x.2 ξ)
    (smooth_val hF0) (hh.comp measurable_subtype_coe) (fun x ξ => by
      show ENNReal.ofReal (‖dbarDot n (Subtype.val : U → V n) (fun x => F0 x.1) x ξ‖ ^ 2) ≤
        h x.1 * ENNReal.ofReal (Levi n (Subtype.val : U → V n) (fun x => φ x.1) x ξ).re
      rw [levi_val hU, dbarDot]
      simp only [db_val hU]
      exact hb x.1 x.2 ξ)
  refine ⟨ext0 F, differentiableOn_extendByZero hU hFh, ?_⟩
  have e1 : ∫⁻ y in U, ENNReal.ofReal (‖F0 y - ext0 F y‖ ^ 2 * Real.exp (-φ y)) =
      wint n (Subtype.val : U → V n) (fun x => F0 x.1 - F x) (fun x => φ x.1) := by
    rw [wint, ← lintegral_val hU]
    refine lintegral_congr fun x => ?_
    simp only [extendByZeroOnSubset_apply_coe]
  have e2 : ∫⁻ y in U, h y * ENNReal.ofReal (Real.exp (-φ y)) =
      ∫⁻ x, h x.1 * ENNReal.ofReal (Real.exp (-φ x.1)) ∂vol n (Subtype.val : U → V n) :=
    (lintegral_val hU _).symm
  rw [e1, e2]
  exact hFi
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
