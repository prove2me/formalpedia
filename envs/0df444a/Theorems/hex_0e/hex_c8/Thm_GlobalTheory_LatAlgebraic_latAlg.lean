-- Prove2me | Theorems.hex_0e.hex_c8.Thm_GlobalTheory_LatAlgebraic_latAlg
-- name    : GlobalTheory.LatAlgebraic.latAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:43:03.972706+00:00
-- url     : https://prove2.me/theorems/0ec8bef1-165b-5f25-83da-66569bb4b3f7
-- title:
--   Lat Algebraic: lat Alg
-- statement:
--   The Lat Algebraic construction uses the lat Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodConstantEqOfCardCmType.lean#L124-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodConstantEqOfCardCmType.lean#L124-L197

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatAlgebraic

theorem GlobalTheory.LatAlgebraic.latAlg : GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals.ZetaDenominators → GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.Statement → EisRule → JetCore → ModelAlg → LatAlg := by sorry
