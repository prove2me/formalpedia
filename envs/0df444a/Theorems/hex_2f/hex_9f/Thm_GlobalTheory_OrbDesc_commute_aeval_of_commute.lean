-- Prove2me | Theorems.hex_2f.hex_9f.Thm_GlobalTheory_OrbDesc_commute_aeval_of_commute
-- name    : GlobalTheory.OrbDesc.commute_aeval_of_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:20.745303+00:00
-- url     : https://prove2.me/theorems/2f9ff359-2910-5dda-993d-1c25f2b9675c
-- title:
--   Orb Desc: commute aeval of commute
-- statement:
--   The Orb Desc construction uses the commute aeval of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjCentralizerLeBlockDiagonalLevi.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjCentralizerLeBlockDiagonalLevi.lean#L14-L20

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_36.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerBasisOfCharpolySeparable
import Definitions.hex_7c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjCentralizerLeBlockDiagonalLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.OrbDesc

theorem GlobalTheory.OrbDesc.commute_aeval_of_commute {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {F f : Module.End K V} (h : Commute F f) (p : K[X]) : Commute F (aeval f p) := by sorry
