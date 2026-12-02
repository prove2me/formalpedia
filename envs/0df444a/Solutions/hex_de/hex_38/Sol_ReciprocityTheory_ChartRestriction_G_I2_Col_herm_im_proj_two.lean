-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.herm_im_proj_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:50.361938+00:00
-- url     : https://prove2.me/submissions/61951d0c-4e0b-434c-a4a6-c4a76ace480b

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Theorems.hex_ce.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_z_im_Ip
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_24.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_decomp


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
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF}
variable (hI : IsSplit P I)
include hI
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {x y : Vsp X.dim} (hx : x ∈ Ip X I) (hy : y ∈ Ip X I) :
    (Hf (p2 (IR I) x) (p2 (IR I) y)).im = (Hf x y).im := by
  rw [Hf_decomp (hK_of hI) x y, Complex.add_im, Complex.im_sum]
  have : ∑ k, (z (IR I) k x * (starRingEnd ℂ) (z (IR I) k y)).im = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, z_im_Ip hx, z_im_Ip hy]; ring
  rw [this, zero_add]
end ReciprocityTheory.ChartRestriction.G.I2.Col
