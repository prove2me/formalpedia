-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.frFixB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:47:01.975746+00:00
-- url     : https://prove2.me/submissions/b8c52fe1-fdcd-4aa5-966f-9100cfdb5b28

import Definitions.hex_96.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerb
import Definitions.hex_0f.hex_72.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpOfPf
import Definitions.hex_c7.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEigPf
import Definitions.hex_30.hex_4d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerbB
import Theorems.hex_3e.hex_a8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_pair_of_balanced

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
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.TB
open scoped ComplexConjugate
open Matrix
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hFix : FrTruncFixSt) (hLE : LinEigSt) : FrTruncFixBSt := by
  intro E _ _ _ H Dw l Xo c _ hs S _ _ _ y C
  obtain ⟨e', hfr, hrig, cc, hT, h0, hsym, hbal, hu⟩ := hFix E H Dw l Xo c hs S y C
  exact ⟨e', hfr, hrig, cc, hT, h0, hsym, fun m ℓ ℓ' hne => pair_of_balanced c (fun a => dLin (C.B.A.act a)) C.uvec
    (fun a ℓ i => hLE E H Dw l Xo c S y C a ℓ i) (cc m) (hbal m) ℓ ℓ' hne, hu⟩
end Formalism.MainNotions.ModuliIntegralCharts.H1
