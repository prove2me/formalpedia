-- Prove2me | Theorems.hex_31.hex_2b.Thm_UpperTheory_V_Sd_Wc_kcTop
-- name    : UpperTheory.V.Sd.Wc.kcTop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T18:03:43.179986+00:00
-- url     : https://prove2.me/theorems/312b5e9a-9b09-5d97-95d7-d18136f3fe42
-- title:
--   Wc: kc Top
-- statement:
--   The Wc construction uses the kc Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CompactBoxLattices/MemParahoricTimesPrincipalCongruenceIff.lean#L107-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CompactBoxLattices/MemParahoricTimesPrincipalCongruenceIff.lean#L107-L126

import Definitions.hex_b6.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_Unitarize
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V.Af Matrix
open UpperTheory.V.Sd.Wc

theorem UpperTheory.V.Sd.Wc.kcTop :
    UpperTheory.V.Sd.Wc.KcTop := by sorry
