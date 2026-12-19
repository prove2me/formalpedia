-- Prove2me | Theorems.hex_05.hex_4c.Thm_UpperTheory_V_Sd_Wc_centChar
-- name    : UpperTheory.V.Sd.Wc.centChar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:02:38.778505+00:00
-- url     : https://prove2.me/theorems/054c199a-67d4-5653-a7a9-08eb95a71941
-- title:
--   Wc: cent Char
-- statement:
--   The Wc construction uses the cent Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CompactBoxLattices/CentChar.lean#L343-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CompactBoxLattices/CentChar.lean#L343-L352

import Definitions.hex_b6.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_Unitarize
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Definitions.hex_b4.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_CentChar
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_68.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx4_corner
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_SpanRing_InMatrixCongruenceModule_corner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Matrix GlobalTheory.PRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR UpperTheory.V.TR Topology
open GlobalTheory.CuspRep (Af GA Ad finGL finId pFin sFin cornerGL corner ratGL)
open UpperTheory.V.Sd.Wc.CentralCharacter

theorem UpperTheory.V.Sd.Wc.centChar :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Sd.Wc.CentChar := by sorry
