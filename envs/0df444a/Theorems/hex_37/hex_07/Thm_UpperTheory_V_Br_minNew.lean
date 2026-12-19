-- Prove2me | Theorems.hex_37.hex_07.Thm_UpperTheory_V_Br_minNew
-- name    : UpperTheory.V.Br.minNew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T17:45:37.926659+00:00
-- url     : https://prove2.me/theorems/37070c41-a5dc-57c4-b446-aa95281103ac
-- title:
--   Br: min New
-- statement:
--   The Br construction uses the min New property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/MinNew.lean#L5-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/MinNew.lean#L5-L29

import Definitions.hex_90.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RnStmt
import Definitions.hex_af.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_ExistsEigenform
import Definitions.hex_f3.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_MinNew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open CongruenceSubgroup UpperTheory.V.Af UpperTheory.V.Sd

theorem UpperTheory.V.Br.minNew :
    UpperTheory.V.Br.MinNew := by sorry
