-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:49:34.176379+00:00
-- url     : https://prove2.me/submissions/2fa8cd9a-8743-4bc6-a50a-418d284335ce

import Definitions.hex_1c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusMatchPf
import Definitions.hex_0d.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusLinv
import Theorems.hex_5f.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_yf_ne_zero
import Theorems.hex_28.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_c_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) (hσ : GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hx : (U.X k).IsOrtho x.1) (i : ReciprocityTheory.ChartRestriction.G.I2.Idx A.T.dim) : wt hU A i ≠ 0 := by
  unfold wt
  split_ifs with h
  · refine mul_ne_zero ?_ ?_
    · exact_mod_cast (Real.sqrt_pos.mpr (c_pos _)).ne'
    · rw [map_ne_zero]
      exact yf_ne_zero A hx _ _
  · refine mul_ne_zero ?_ (yf_ne_zero A hx _ _)
    exact_mod_cast (Real.sqrt_pos.mpr (c_pos _)).ne'
end ReciprocityTheory.ChartRestriction.G.PullbackSections
