-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.MI.inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:24.737895+00:00
-- url     : https://prove2.me/submissions/b6a4bf06-381d-4ae2-a999-a30a1700ad61

import Definitions.hex_46.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfJ
import Definitions.hex_ec.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfK
import Theorems.hex_2b.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_norm_dmin_last
import Theorems.hex_ca.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_uf_lu_eS
import Theorems.hex_0e.hex_0f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_rmul_assoc__b4e3d4f6ddc7
import Theorems.hex_f5.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_densY_eq
import Theorems.hex_4d.hex_d7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_L__diag_9e328cd12959
import Theorems.hex_44.hex_2b.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_MI__0_upper_9db1d5f297f4
import Theorems.hex_98.hex_d1.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_normSq__0_diag_d4b194bb0a12
import Theorems.hex_db.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_UF_mem
import Theorems.hex_79.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_Wf_rmul_UF
import Theorems.hex_36.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_Wf_rmul_not_dom
import Theorems.hex_ac.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_exponent_identity
import Theorems.hex_98.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_lintegral_upper
import Theorems.hex_4f.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_measurableSet_Cy
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_measurable_normSq_jacU
import Theorems.hex_6f.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_abs_re_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData Finset
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.MI
theorem _root_.solution {x0 : Frame X.Ψ r} (hx0 : X.IsOrtho x0) {φ : Frame X.Ψ r → ENNReal}
    (hφ : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, φ (rmul x b) = φ x) (x : LoI X.Ψ r → ℂ) :
    ∫⁻ y, (if ∀ τ b, y (dI τ b) ≠ 0 then
      ENNReal.ofReal (Complex.normSq (jacU y)) * gI X x0 φ (lu ((eS X.Ψ r).symm (x, y))) else 0) =
      GLo X x0 φ x * K0 X.Ψ r := by
  set Y := rmul x0 (NF X x) with hYd
  have hrw : ∀ y, gI X x0 φ (lu ((eS X.Ψ r).symm (x, y))) = φ (rmul Y (UF X y)) * Wf X (rmul Y (UF X y)) := by
    intro y; simp only [gI, uf_lu_eS, rmul_assoc', hYd]
  by_cases hY : Y ∈ X.dom
  · have hpt : ∀ y, (if ∀ τ b, y (dI τ b) ≠ 0 then
        ENNReal.ofReal (Complex.normSq (jacU y)) * gI X x0 φ (lu ((eS X.Ψ r).symm (x, y))) else 0) =
        φ Y * (ENNReal.ofReal (Complex.normSq (jacU y)) * (Cy X.Ψ r).indicator 1 (Lβ (β0 X Y) y)) := by
      intro y
      split_ifs with hd
      · rw [hrw, hφ Y hY _ (UF_mem X hd), Wf_rmul_UF X hY hd]; ring
      · push_neg at hd
        obtain ⟨τ, b, hb⟩ := hd
        have hC : Lβ (β0 X Y) y ∉ Cy X.Ψ r := fun hC => by
          have := ((hC (dI τ b)).1 rfl).1
          rw [Lβ_diag _ (β0_upper X hY) y τ b, hb, mul_zero, norm_zero] at this
          norm_num at this
        rw [Set.indicator_of_notMem hC]; simp
    have hmeas : Measurable fun y : UpI X.Ψ r → ℂ =>
        ENNReal.ofReal (Complex.normSq (jacU y)) * (Cy X.Ψ r).indicator 1 (Lβ (β0 X Y) y) :=
      measurable_normSq_jacU.mul ((measurable_one.indicator measurableSet_Cy).comp
        (LinearMap.continuous_of_finiteDimensional (Lβ (β0 X Y))).measurable)
    have hdiag : ∀ τ b, β0 X Y τ b b ≠ 0 := fun τ b h0 => by
      have := normSq_β0_diag X hY τ b
      rw [h0, map_zero] at this
      exact (abs_re_pos X hY τ b).ne this
    rw [lintegral_congr hpt, lintegral_const_mul _ hmeas, lintegral_upper _ (β0_upper X hY) hdiag,
      exponent_identity X hY (norm_dmin_last X hx0 x), GLo, if_pos hY, densY_eq, mul_assoc]
  · have hpt : ∀ y, (if ∀ τ b, y (dI τ b) ≠ 0 then
        ENNReal.ofReal (Complex.normSq (jacU y)) * gI X x0 φ (lu ((eS X.Ψ r).symm (x, y))) else 0) = 0 := by
      intro y
      split_ifs with hd
      · rw [hrw, Wf_rmul_not_dom X hY (UF_mem X hd), mul_zero, mul_zero]
      · rfl
    rw [lintegral_congr hpt, lintegral_zero, GLo, if_neg hY, zero_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.MI
