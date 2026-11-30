-- Prove2me | solution 1 for Formalism.L2.etaN_eq_etaJ_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:32.468136+00:00
-- url     : https://prove2.me/submissions/05d98db0-3e0f-446b-942b-06d904a40176

import Definitions.hex_7a.hex_98.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdL
import Definitions.hex_fa.hex_eb.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverSplit
import Definitions.hex_d6.hex_6b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverMain
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a7.hex_4c.Thm_Formalism_L2_etaN_eq_etaJ_of_statement
import Theorems.hex_9b.hex_cd.Thm_Formalism_L2_splitEx_of_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M) (h : ReciprocityTheory.ChartRestriction.L3H.HeckeStdStatement)
    (HT : HeckeTied D M) (hstar : ∀ z : D.host.E, D.host.conj z = IsCMField.complexConj _ z) {j : ℕ}
    {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) :
    etaN T j w = D.what₂.etaJ j w :=
  etaN_eq_etaJ_of_statement T h HT (splitEx_of_star hstar) h1 h2 hw
end Formalism.L2
