-- Prove2me | Theorems.hex_10.hex_60.Thm_UpperTheory_V_Br_wtVec
-- name    : UpperTheory.V.Br.wtVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:48:30.959473+00:00
-- url     : https://prove2.me/theorems/106077ee-3ee6-54be-a565-43f381322476
-- title:
--   Br: wt Vec
-- statement:
--   The Br construction uses the wt Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/LieX0EqRaisingLowering.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/LieX0EqRaisingLowering.lean#L108-L113

import Definitions.hex_90.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RnStmt
import Definitions.hex_4a.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RotEig
import Definitions.hex_74.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_LieX0EqRaisingLowering
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Matrix UpperTheory.V
open UpperTheory.V.Br.WeightVectorLie

theorem UpperTheory.V.Br.wtVec :
    UpperTheory.V.Br.WtVec := by sorry
