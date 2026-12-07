-- Prove2me | Theorems.hex_3a.hex_19.Thm_GlobalTheory_CompanionTheory_RSCompact_continuous_finAt
-- name    : GlobalTheory.CompanionTheory.RSCompact.continuous_finAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:33.487559+00:00
-- url     : https://prove2.me/theorems/3a196df1-580f-5d8e-a71a-48cb2417e78c
-- title:
--   RSCompact: continuous fin At
-- statement:
--   The RSCompact construction uses the continuous fin At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicThird.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicThird.lean#L25-L27

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
import Theorems.hex_8a.hex_b1.Thm_GroundTheory_Automorphic_Reduction_continuous_finAt
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Ad3 Ad3.R
open GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact finAt_mul infAt_mul finAt_one infAt_one)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCompact

theorem GlobalTheory.CompanionTheory.RSCompact.continuous_finAt (v : Pl) : Continuous (finAt v : G2 → GL (Fin 2) (Qv v)) := by sorry
