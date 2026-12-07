-- Prove2me | Theorems.hex_30.hex_09.Thm_GlobalTheory_CompanionTheory_RankinStepC_sum_step
-- name    : GlobalTheory.CompanionTheory.RankinStepC.sum_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:56.255221+00:00
-- url     : https://prove2.me/theorems/300950d9-e681-50c9-811d-75fddbc5813c
-- title:
--   Rankin Step C: sum step
-- statement:
--   The Rankin Step C construction uses the sum step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L305-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L305-L386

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

theorem GlobalTheory.CompanionTheory.RankinStepC.sum_step (ω : Fˣ →* ℂˣ) {n : ℕ} (f : GL (Fin 2) F → ℂ) (hn : 1 ≤ n)
    (hker : unitFiltrationUnits F n ≤ ω.ker)
    (hf : ∀ x d, GammaZeroLevelMembership n x d → ∀ g, f (g * x) = ((ω d : ℂˣ) : ℂ) * f g)
    {ϖ ϖ' : Fˣ} {B B' : Finset F} (hB : Reps ϖ B) (hB' : Reps ϖ' B') {x : GL (Fin 2) F} {d : Fˣ}
    (hx : GammaZeroLevelMembership n x d) (g : GL (Fin 2) F) :
    ∑ b ∈ B, f (g * x * upm ϖ b) = ((ω d : ℂˣ) : ℂ) * ∑ b ∈ B', f (g * upm ϖ' b) := by sorry
