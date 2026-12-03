-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.FM.inner_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:12:09.131171+00:00
-- url     : https://prove2.me/submissions/cfc7b8e5-c190-4926-9454-af3ac15133d8

import Definitions.hex_7f.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FrameMeasStatementPfB
import Definitions.hex_b1.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FrameMeasStatementPfC
import Theorems.hex_13.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FM_measurable_fI
import Theorems.hex_9e.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FM_not_dom_rmul
import Theorems.hex_0e.hex_0f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_rmul_assoc__b4e3d4f6ddc7
import Theorems.hex_4f.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FM_Jp_le
import Theorems.hex_db.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_UF_mem
import Theorems.hex_2b.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_norm_dmin_last
import Theorems.hex_ca.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_uf_lu_eS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FM
open NumberField Matrix MeasureTheory Topology ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
attribute [local instance] haarF haarIx
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.FM
theorem _root_.solution {x0 : Frame X.Ψ r} (hx0 : X.IsOrtho x0) {C : Set (Frame X.Ψ r)} (hCm : MeasurableSet C)
    (hCd : C ⊆ X.dom) {R0 : ℝ} (hR0 : ∀ x ∈ C, ∀ τ a b, ‖β0 X x τ a b‖ ≤ R0)
    {G : Frame X.Ψ r → ℝ≥0∞} (hGinv : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, G (rmul x b) = G x)
    (x : LoI X.Ψ r → ℂ) :
    ∫⁻ y, (if ∀ τ b, y (dI τ b) ≠ 0 then ENNReal.ofReal (Complex.normSq (jacU y)) *
      C.indicator G (ufC X (LA (fun τ => mat x0 τ) (lu ((eS X.Ψ r).symm (x, y))))) else 0) ≤
      KR X R0 * GLo X x0 ({p | Jp X C p ≠ 0}.indicator G) x := by
  set p := rmul x0 (NF X x) with hpdef
  have hg : ∀ y, C.indicator G (ufC X (LA (fun τ => mat x0 τ) (lu ((eS X.Ψ r).symm (x, y))))) =
      C.indicator G (rmul p (UF X y)) := by
    intro y
    change C.indicator G (rmul x0 (uf X (lu ((eS X.Ψ r).symm (x, y))))) = _
    rw [uf_lu_eS, rmul_assoc']
  by_cases hp : p ∈ X.dom
  · have hmeas : Measurable fun y => fI X C (p, y) :=
      (measurable_fI X hCm).comp (measurable_const.prodMk measurable_id)
    calc _ = ∫⁻ y, G p * fI X C (p, y) := lintegral_congr fun y => by
            simp only [fI]
            split_ifs with hd
            · rw [hg y]
              by_cases hxC : rmul p (UF X y) ∈ C
              · rw [Set.indicator_of_mem hxC, Set.indicator_of_mem hxC, hGinv p hp _ (UF_mem X hd),
                  Pi.one_apply, mul_one, mul_comm]
              · simp [Set.indicator_of_notMem hxC]
            · rw [mul_zero]
      _ = G p * Jp X C p := lintegral_const_mul _ hmeas
      _ ≤ KR X R0 * GLo X x0 ({p | Jp X C p ≠ 0}.indicator G) x := by
          unfold GLo
          rw [if_pos hp]
          by_cases hJ : Jp X C p = 0
          · rw [hJ, mul_zero]; exact bot_le
          · rw [Set.indicator_of_mem (show p ∈ {p | Jp X C p ≠ 0} from hJ)]
            calc G p * Jp X C p ≤ G p * (ENNReal.ofReal (densY X p) * KR X R0) := by
                  gcongr; exact Jp_le X hCd hR0 hp (fun τ => norm_dmin_last X hx0 x τ)
              _ = KR X R0 * (G p * ENNReal.ofReal (densY X p)) := by ring
  · calc _ = ∫⁻ y, (0 : ℝ≥0∞) := lintegral_congr fun y => by
            split_ifs with hd
            · rw [hg y, Set.indicator_of_notMem (not_dom_rmul X hCd hp hd), mul_zero]
            · rfl
      _ = 0 := lintegral_zero
      _ ≤ _ := bot_le
end ReciprocityTheory.ChartRestriction.G.AR.Up.FM
