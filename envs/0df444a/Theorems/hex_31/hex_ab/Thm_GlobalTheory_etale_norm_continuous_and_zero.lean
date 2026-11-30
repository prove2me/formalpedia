-- Prove2me | Theorems.hex_31.hex_ab.Thm_GlobalTheory_etale_norm_continuous_and_zero
-- name    : GlobalTheory.etale_norm_continuous_and_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T22:18:51.047428+00:00
-- url     : https://prove2.me/theorems/31ab671d-54aa-4792-aa8b-e6dcea66ba75
-- title:
--   Global Theory: etale norm continuous and zero
-- statement:
--   The Global Theory construction uses the etale norm continuous and zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousEtaleHermitianPairNormAndMapZero.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousEtaleHermitianPairNormAndMapZero.lean#L8-L27

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_c6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousEtaleHermitianPairNormAndMapZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory

theorem GlobalTheory.etale_norm_continuous_and_zero (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E]
    [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) : Continuous A.NL ∧ A.NL 0 = 0 := by sorry
