-- Prove2me | Theorems.hex_02.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Lines_Lift_coord_smul
-- name    : GlobalTheory.CompanionTheory.Ar.Lines.Lift.coord_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:03:38.471775+00:00
-- url     : https://prove2.me/theorems/02e012f6-1b34-5e4d-b9cc-d4ad73be7644
-- title:
--   Lift: coord smul
-- statement:
--   The Lift construction uses the coord smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/SpanBaseChangeCoordinates.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/SpanBaseChangeCoordinates.lean#L23-L31

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_6a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines GlobalTheory.CompanionTheory.Ar.Lines.Lift
open ComplexAt
noncomputable section
variable {L : Type} [Field L] [NumberField L] {K : Type} [Field K] [NumberField K] [Algebra L K]
  {E : Type} [AddCommGroup E] [Module (𝓞 L) E]

theorem GlobalTheory.CompanionTheory.Ar.Lines.Lift.coord_smul (τ : K →+* ℂ) (b : 𝓞 K) (X : 𝓞 K ⊗[𝓞 L] E) :
    baseChangeCoord τ ((1 : ComplexAt τ) ⊗ₜ[𝓞 K] (b • X)) =
      τ (b : K) • baseChangeCoord τ ((1 : ComplexAt τ) ⊗ₜ[𝓞 K] X) := by sorry
