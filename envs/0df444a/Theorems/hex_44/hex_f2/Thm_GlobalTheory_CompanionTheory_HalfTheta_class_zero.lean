-- Prove2me | Theorems.hex_44.hex_f2.Thm_GlobalTheory_CompanionTheory_HalfTheta_class_zero
-- name    : GlobalTheory.CompanionTheory.HalfTheta.class_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:34.199527+00:00
-- url     : https://prove2.me/theorems/44f2e77e-fcee-5a1a-9ea3-6ea5f756ef3f
-- title:
--   Half Theta: class zero
-- statement:
--   The Half Theta construction uses the class zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L61-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L61-L80

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7b.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImPosScaledUpperHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfTheta
open Complex
open scoped Real

theorem GlobalTheory.CompanionTheory.HalfTheta.class_zero {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (x : ℕ) :
    HasSum (fun j : ℤ => ee ((((x : ℤ) + m * j : ℤ) : ℂ) ^ 2 * τ))
      ((-2 * I * τ) ^ (-(1 / 2 : ℂ)) * (m : ℂ)⁻¹ * jacobiTheta₂ (x / m) (-1 / (2 * (m : ℂ) ^ 2 * τ))) := by sorry
