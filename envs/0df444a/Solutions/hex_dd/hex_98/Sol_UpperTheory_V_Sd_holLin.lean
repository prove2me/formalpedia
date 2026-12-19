-- Prove2me | solution 1 for UpperTheory.V.Sd.holLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T15:03:23.773082+00:00
-- url     : https://prove2.me/submissions/88eb1f45-846c-49b2-b04d-1811beb11cc8

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_44.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeckeOperatorsCommuteOnAutomorphicForms
import Definitions.hex_54.hex_2b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PrincipalCongruenceAntitone
import Definitions.hex_dc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolLin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_70.hex_ff.Thm_UpperTheory_Reformulated_B_Gr32_holLin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V.Af
open UpperTheory.V UpperTheory.V.Sd
namespace UpperTheory.V.Sd
theorem _root_.solution :
    UpperTheory.V.Sd.HolLin :=
  _root_.UpperTheory.Reformulated.B.Gr32.holLin
end UpperTheory.V.Sd
