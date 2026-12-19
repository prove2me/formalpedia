-- Prove2me | Theorems.hex_0d.hex_91.Thm_UpperTheory_V_Sd_pStab
-- name    : UpperTheory.V.Sd.pStab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:54:44.109431+00:00
-- url     : https://prove2.me/theorems/0d91edbc-9035-5c36-b8e1-bcee615e1b4a
-- title:
--   Sd: p Stab
-- statement:
--   The Sd construction uses the p Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/SpanUnif.lean#L162-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/SpanUnif.lean#L162-L193

import Definitions.hex_78.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_Adelise
import Definitions.hex_ed.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UopSum
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_1d.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SpanUnif
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing UpperTheory.V UpperTheory.V.Sd Formalism.L2.Host Formalism.ConjugateSelfDual

theorem UpperTheory.V.Sd.pStab :
    UpperTheory.V.Sd.PStab := by sorry
