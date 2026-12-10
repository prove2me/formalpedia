-- Prove2me | Theorems.hex_0d.hex_cf.Thm_GlobalTheory_BigOn_Exp_SerBase_ownUnit
-- name    : GlobalTheory.BigOn.Exp.SerBase.ownUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:20:00.494612+00:00
-- url     : https://prove2.me/theorems/0dcf73ba-dfd3-5958-9a7b-2c621b7501ec
-- title:
--   Ser Base: own Unit
-- statement:
--   The Ser Base construction uses the own Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OwnPrimeIsUnitAtPlace.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OwnPrimeIsUnitAtPlace.lean#L27-L49

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_02.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OwnPrimeIsUnitAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

theorem GlobalTheory.BigOn.Exp.SerBase.ownUnit : OwnUnit := by sorry
