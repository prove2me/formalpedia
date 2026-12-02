-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.int_PhiE_jj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:12:23.259522+00:00
-- url     : https://prove2.me/submissions/b78c5e9e-5c7f-47ce-a6c9-f93832dc74b4

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_e3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_continuous_pointNormSq_quotient
import Theorems.hex_8a.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_wc_nonneg
import Theorems.hex_e0.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_PhiE_jj
import Theorems.hex_4c.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_lint_fd_shift
import Theorems.hex_e8.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_I2_lemS_periodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
variable {β} (hβ : β ∈ (YB hI hP P.q).Sec P.q)
include hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (v : Vsp X.dim) :
    ∫⁻ t in ZSpan.fundamentalDomain (YB hI hP P.q).b, PhiE hI hP β (v + jj (IR I) t) =
      AE X I P.q v * ∫⁻ t in ZSpan.fundamentalDomain (YB hI hP P.q).b,
        ENNReal.ofReal ((YB hI hP P.q).ptN2 P.q β t) := by
  simp only [PhiE_jj hI hP hβ]
  have hc := continuous_pointNormSq_quotient hI hP hβ
  rw [lintegral_tsum (fun c => (Continuous.measurable (by fun_prop : Continuous fun t =>
      wc X I P.q c v * (YB hI hP P.q).ptN2 P.q β
        (wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim)) + t))).ennreal_ofReal.aemeasurable)]
  simp_rw [ENNReal.ofReal_mul (wc_nonneg _ v)]
  have hsh : ∀ a : EuclideanSpace ℂ (Fin (gB (IR I))),
      ∫⁻ t in ZSpan.fundamentalDomain (YB hI hP P.q).b, ENNReal.ofReal ((YB hI hP P.q).ptN2 P.q β (a + t)) =
        ∫⁻ t in ZSpan.fundamentalDomain (YB hI hP P.q).b, ENNReal.ofReal ((YB hI hP P.q).ptN2 P.q β t) := by
    intro a
    simp_rw [add_comm a]
    exact lint_fd_shift (YB hI hP P.q).b (fun t => ENNReal.ofReal ((YB hI hP P.q).ptN2 P.q β t))
      (fun γ hγ x => by beta_reduce; rw [add_comm x γ, lemS_periodic _ _ hβ hγ]) a
  have hterm : ∀ c : Qc X I, ∫⁻ t in ZSpan.fundamentalDomain (YB hI hP P.q).b,
      ENNReal.ofReal (wc X I P.q c v) * ENNReal.ofReal ((YB hI hP P.q).ptN2 P.q β
        (wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim)) + t)) =
      ENNReal.ofReal (wc X I P.q c v) * ∫⁻ t in ZSpan.fundamentalDomain (YB hI hP P.q).b,
        ENNReal.ofReal ((YB hI hP P.q).ptN2 P.q β t) := by
    intro c
    rw [lintegral_const_mul _ ((by fun_prop : Continuous fun t => (YB hI hP P.q).ptN2 P.q β
        (wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim)) + t)).measurable.ennreal_ofReal), hsh]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right]
  rfl
end ReciprocityTheory.ChartRestriction.G.I2.Col
