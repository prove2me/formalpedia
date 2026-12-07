-- Prove2me | Theorems.hex_07.hex_b4.Thm_GlobalTheory_CompanionTheory_RSCompact_exists_lift
-- name    : GlobalTheory.CompanionTheory.RSCompact.exists_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:47.536605+00:00
-- url     : https://prove2.me/theorems/07b4a3cc-63b4-59c1-8d03-170850e67813
-- title:
--   RSCompact: exists lift
-- statement:
--   The RSCompact construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicThird.lean#L42-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicThird.lean#L42-L61

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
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

theorem GlobalTheory.CompanionTheory.RSCompact.exists_lift (hL : ∀ (v : Pl) (x : GL (Fin 2) (Qv v)), ∃ h, IsLoc2 v x h)
    (y : ∀ v : Pl, GL (Fin 2) (Qv v)) (T : Finset Pl) :
    ∃ h : G2, (∀ v ∈ T, finAt v h = y v) ∧ (∀ v ∉ T, finAt v h = 1) ∧ ∀ w, infAt w h = 1 := by sorry
