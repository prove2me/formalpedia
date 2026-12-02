-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.translation_zeroModeLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:07:14.405673+00:00
-- url     : https://prove2.me/submissions/3aa09838-9dd9-40b9-aae2-a68ff77d1da1

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Theorems.hex_11.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_zeroModeLift_add_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (q : ℕ) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP q).Sec q)
include hI hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {x : Vsp X.dim} (hx : x ∈ Ip X I) : Uh X q x (F0 I q β) = F0 I q β := by
  funext v
  have h := zeroModeLift_add_lattice hI hP q hβ hx (v - x)
  rw [sub_add_cancel] at h
  have h2 : Hf (v - x) x = Hf v x - Hf x x := by
    simp only [Hf, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [h2] at h
  simp only [Uh, Uq]
  rw [h]
  have he : (q : ℂ) * Real.pi * (Hf v x - Hf x x) + q * Real.pi * Hf x x / 2 =
      q * Real.pi * Hf v x - q * Real.pi * Hf x x / 2 := by ring
  rw [he]; ring
end ReciprocityTheory.ChartRestriction.G.I2.Col
