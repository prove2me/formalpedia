-- Prove2me | Theorems.hex_40.hex_9d.Thm_GlobalTheory_CompanionTheory_AnForm_PshLocal_isPsh_of_locally
-- name    : GlobalTheory.CompanionTheory.AnForm.PshLocal.isPsh_of_locally
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:54:07.914943+00:00
-- url     : https://prove2.me/theorems/409d328a-13c2-5499-8711-a346df5b5855
-- title:
--   Psh Local: is Psh of locally
-- statement:
--   The Psh Local construction uses the is Psh of locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlurisubharmonicLocal.lean#L15-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlurisubharmonicLocal.lean#L15-L99

import Mathlib
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f8.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnForm GlobalTheory.CompanionTheory.AnForm.PshLocal
open Filter Topology ReciprocityTheory.AnForm.A

theorem GlobalTheory.CompanionTheory.AnForm.PshLocal.isPsh_of_locally :
    ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (φ : (Fin n → ℂ) → ℝ), IsOpen U →
      (∀ z ∈ U, ∃ V : Set (Fin n → ℂ), IsOpen V ∧ z ∈ V ∧ ReciprocityTheory.AnForm.A.IsPsh V φ) →
      ReciprocityTheory.AnForm.A.IsPsh U φ := by sorry
