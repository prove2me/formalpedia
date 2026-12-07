-- Prove2me | Theorems.hex_25.hex_69.Thm_GlobalTheory_CompanionTheory_RankinStepC_mem_pow_mul
-- name    : GlobalTheory.CompanionTheory.RankinStepC.mem_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:11.190493+00:00
-- url     : https://prove2.me/theorems/2569fd6d-8cca-55c5-880d-28a1c7703118
-- title:
--   Rankin Step C: mem pow mul
-- statement:
--   The Rankin Step C construction uses the mem pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L43-L47

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinStepC.mem_pow_mul (n : ℕ) (y : F) :
    (((unifUnit F)⁻¹ ^ n : Fˣ) : F) * y ∈ 𝒪[F] ↔ valuation F y ≤ Pv F ^ n := by sorry
