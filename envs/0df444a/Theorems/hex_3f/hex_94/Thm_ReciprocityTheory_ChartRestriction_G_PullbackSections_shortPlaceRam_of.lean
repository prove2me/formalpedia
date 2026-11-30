-- Prove2me | Theorems.hex_3f.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_shortPlaceRam_of
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.shortPlaceRam_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:35:18.20736+00:00
-- url     : https://prove2.me/theorems/3f94882d-05e7-5813-8557-5f155c8dea20
-- title:
--   Pullback Sections: short Place Ram of
-- statement:
--   The Pullback Sections construction uses the short Place Ram of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L276-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L276-L290

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.shortPlaceRam_of (hN : ShortFreeNSt) (hV : ShortValChartSt) (hCR : ChartValueRamifiedAnyLevel)
    (D : D7) (hOff : PdOffRamD D) (T : Full D) (hF : LawsFull T) (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j) (g : T.toTop.R j)
    (hg : g ∈ T.toTop.sh j w) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.toTop.PtA j la) (p : ℕ)
    (hp : p ∈ ({2, D.host.q, D.host.d} : Finset ℕ)) (hpl : (p : 𝓞 T.Q.c.F) ∈ la.asIdeal) :
    (((-(((vLa la (p : T.Q.c.F) : ℤ) : ℝ) * vdP D p * (Formalism.MainNotions.WeightAlgebra.DF w : ℝ) / 2)) : ℝ) : EReal) ≤ vAtV y g := by sorry
