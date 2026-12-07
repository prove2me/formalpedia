-- Prove2me | Theorems.hex_08.hex_46.Thm_GlobalTheory_CompanionTheory_RsWhittaker_whittaker_value
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.whittaker_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:34.312881+00:00
-- url     : https://prove2.me/theorems/0846bd49-1c8e-544a-a3b2-351c90d33253
-- title:
--   Rs Whittaker: whittaker value
-- statement:
--   The Rs Whittaker construction uses the whittaker value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L343-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L343-L390

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GlobalTheory.CompanionTheory.RsWhittaker.whittaker_value {k N : ℕ} [NeZero N] {f : UpperHalfPlane → ℂ} {a : ℕ → ℂ} {ω : HeckeCharacter ℚ} {φ : G2 → ℂ}
    (hexp : ∀ τ : UpperHalfPlane, HasSum (fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * n * τ)) (f τ))
    (h1 : a 1 = 1) (hl : Lift k N f ω φ) (t : ℝˣ) : Wh φ (realEmb (dg2 t 1)) = WR k t := by sorry
