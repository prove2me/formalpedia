-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink.ramOverZ_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:25:39.491581+00:00
-- url     : https://prove2.me/submissions/0fc6f5af-1bc7-4e0c-aa0b-d1b2f0440809

import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_b6.hex_76.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorSt
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Theorems.hex_03.hex_c4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_liesOver_resChar
import Theorems.hex_2b.hex_86.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_span_resChar_ne_bot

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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink
open Formalism.L2.Pj.Crude
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink
theorem _root_.solution : ramOverZ la ≠ 0 := by
  have := liesOver_resChar la
  exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver la.asIdeal (span_resChar_ne_bot la)
end Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink
