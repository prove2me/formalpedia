-- Prove2me | Theorems.hex_0e.hex_06.Thm_UpperTheory_V_Sd_Wc_hkReps
-- name    : UpperTheory.V.Sd.Wc.hkReps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T18:11:42.888711+00:00
-- url     : https://prove2.me/theorems/0e06d240-0d1c-5adf-8247-0a8df2cd1bb3
-- title:
--   Wc: hk Reps
-- statement:
--   The Wc construction uses the hk Reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CompactBoxLattices/HkReps.lean#L6-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CompactBoxLattices/HkReps.lean#L6-L45

import Definitions.hex_b6.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_Unitarize
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_29.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_HkReps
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
open NumberField IsDedekindDomain IsLocalRing UpperTheory.V UpperTheory.V.Sd Formalism.L2.Host

theorem UpperTheory.V.Sd.Wc.hkReps :
    UpperTheory.V.Sd.UopSum → UpperTheory.V.Sd.Wc.HkReps := by sorry
