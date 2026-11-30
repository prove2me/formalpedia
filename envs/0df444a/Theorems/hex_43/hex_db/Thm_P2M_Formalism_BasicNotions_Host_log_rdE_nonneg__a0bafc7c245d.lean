-- Prove2me | Theorems.hex_43.hex_db.Thm_P2M_Formalism_BasicNotions_Host_log_rdE_nonneg__a0bafc7c245d
-- name    : P2M_Formalism_BasicNotions_Host_log_rdE_nonneg__a0bafc7c245d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:37:49.625079+00:00
-- url     : https://prove2.me/theorems/43dbe717-dc9e-4374-a257-9b5b1b715b3e
-- title:
--   P2 M Formalism Basic Notions Host log rd E nonneg  a0bafc7c245d: P2 M Formalism Basic Notions Host log rd E nonneg  a0bafc7c245d
-- statement:
--   The P2 M Formalism Basic Notions Host log rd E nonneg  a0bafc7c245d construction uses the P2 M Formalism Basic Notions Host log rd E nonneg  a0bafc7c245d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadCount.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadCount.lean#L13-L16

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_BasicNotions_Host_log_rdE_nonneg__a0bafc7c245d : 0 ≤ Real.log H.rdE := by sorry

alias «Formalism».«BasicNotions».«Host».«log_rdE_nonneg'» := P2M_Formalism_BasicNotions_Host_log_rdE_nonneg__a0bafc7c245d
