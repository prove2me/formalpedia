-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.khw_layer_succ_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:11:39.386933+00:00
-- url     : https://prove2.me/submissions/36ea714f-1959-4ed7-b5fc-887ab7aa68e6

import Definitions.hex_5c.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerWeight
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Definitions.hex_77.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_BochIneq
import Definitions.hex_5d.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBound
import Theorems.hex_e1.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_bAct_isGlRep
import Theorems.hex_76.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_bochner_ineq
import Theorems.hex_e7.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_casimirK_khwVec
import Theorems.hex_a3.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_khw_big_weight
import Theorems.hex_d3.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_lift_layer
import Theorems.hex_6d.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_phi_Wm_position
import Theorems.hex_fd.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_position_perp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hmono : StrictAnti lam) {h : ℝ} (hh : GapAtLeast ε lam h)
    (hbig : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h) (k : ℕ) {μ : Fin n → ℝ} {w : M}
    (hw : w ∈ layer ε E V (k + 1)) (hperp : ∀ u ∈ layer ε E V k, inner ℂ u w = 0)
    (hw0 : w ≠ 0) (hμ : IsKHWVec ε E μ w) :
    IsNCSum ε (k + 1) (μ - lowK ε lam) ∧
      casValK ε (lowK ε lam) + 2 * ((k : ℝ) + 1) * (h - n + 1) ≤ casValK ε μ := by
  have hVfd : FiniteDimensional ℂ V := hV.1
  have hVk : IsKStableSub ε E V := hV.2.1

  obtain ⟨P, hP, hP0, hPμ, hPperp⟩ := lift_layer hE hU hVfd hVk hw hperp hμ hw0
  refine ⟨khw_big_weight hE hV hP hP0 hPμ, ?_⟩

  have hposition : ∀ i κ, slice i κ P ∈ Wp ε E V := by
    intro i
    refine position_perp hE hU hV hmono hh hbig i hP ?_
    intro F hF hFm
    exact hPperp F hF (phi_Wm_position hE hU hV hc hmono hh hbig i hF hFm)
  have hB := bochner_ineq hE hU hV hmono hh hbig hP hposition
  have hcas : casimirK ε (bAct E (k + 1)) P = ((casValK ε μ : ℝ) : ℂ) • P :=
    casimirK_khwVec ε (bAct_isGlRep hE (k + 1)) hPμ
  have hre : RCLike.re (inner ℂ (((casValK ε μ : ℝ) : ℂ) • P) P) = casValK ε μ * ‖P‖ ^ 2 := by
    first
    | (rw [inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
          ← RCLike.re_to_complex, inner_self_eq_norm_sq]; done)
    | (rw [inner_smul_real_left, RCLike.smul_re, inner_self_eq_norm_sq, smul_eq_mul]; done)
    | (simp [inner_smul_left, inner_self_eq_norm_sq_to_K]; done)
    | (simp [inner_smul_left, inner_self_eq_norm_sq_to_K]; ring)
  rw [hcas, hre] at hB
  have hpos : 0 < ‖P‖ ^ 2 := by
    have := norm_pos_iff.mpr hP0
    positivity
  have hle := le_of_mul_le_mul_right hB hpos
  push_cast at hle
  linarith
end ReciprocityTheory.ChartRestriction.DS
