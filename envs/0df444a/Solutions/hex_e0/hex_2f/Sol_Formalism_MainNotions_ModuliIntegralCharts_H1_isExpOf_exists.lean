-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.isExpOf_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:13:29.289063+00:00
-- url     : https://prove2.me/submissions/5147a368-8d53-4329-b4f7-da744c37963e

import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_11.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_PderivSecondEvFirstPointEqZero
import Definitions.hex_a0.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ActLin
import Definitions.hex_0f.hex_72.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpOfPf
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_isExpOf_expPhi
import Theorems.hex_55.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_logSt
import Theorems.hex_90.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_formal_exp_law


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
    {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S]
    {y : FrPt Xo c S} (C : ChartAt Xo c y) :
    ∃ φ : Fin C.d → MvPowerSeries (Fin 1 × Fin (dL Dw)) S, IsExpOf C.B.G.F C.uvec φ := by
  obtain ⟨ℓ, hℓ0, hℓ1, hadd⟩ := ReciprocityTheory.ChartRestriction.G.TB.LogPf.logSt S C.d C.B.G
  obtain ⟨ε, hinv, htr⟩ := formal_exp_law S C.d C.B.G ℓ hℓ0 hℓ1 hadd
  exact ⟨ExpOf.expPhi C.uvec ε, isExpOf_expPhi C.B.G C.uvec ℓ ε hℓ1 hinv htr⟩
end Formalism.MainNotions.ModuliIntegralCharts.H1
