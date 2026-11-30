-- Prove2me | Theorems.hex_2e.hex_c8.Thm_GlobalTheory_FockAlg_isFockIsometry_of_fockData
-- name    : GlobalTheory.FockAlg.isFockIsometry_of_fockData
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:07:51.807053+00:00
-- url     : https://prove2.me/theorems/2ec8ffea-cf50-429f-be69-48e92b2291e9
-- title:
--   Fock Alg: is Fock Isometry of fock Data
-- statement:
--   The Fock Alg construction uses the is Fock Isometry of fock Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsFockIPOfFockData.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsFockIPOfFockData.lean#L44-L47

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAlg
open Formalism.BasicNotions.TH

theorem GlobalTheory.FockAlg.isFockIsometry_of_fockData {p q r s : ℕ} {T0 : GrpData (p * r + q * s) (p * s + q * r)}
    {T1 : GrpData p q} {T2 : GrpData r s} (F : FockData T0 T1 T2) : IsFockIP F.ι := by sorry
