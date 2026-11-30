-- Prove2me | solution 1 for GlobalTheory.T.blkF_properStep_injective_blockDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:58.81483+00:00
-- url     : https://prove2.me/submissions/7eb6bd04-9078-4f78-a699-a4648a505ba0

import Mathlib
import Definitions.hex_56.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlkFProperStepInjectiveBlockDiag
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_cf.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlkFProperStepInjectiveBlockDiagStatement
import Theorems.hex_b2.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Blocks_blocks_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (p q : ℕ) (Ω : Type) [Field Ω] (K₀ : Type), (∀ r, blkF Ψ p q K₀ r = none ↔ ¬ IsProperStep (p + q) p r.2) ∧ (∀ r r' k, blkF Ψ p q K₀ r = some k → blkF Ψ p q K₀ r' = some k → r = r') ∧ ∀ τ : Ψ, IsBlockDiag p (gMat p q Ω τ) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.FMX.Blocks.blocks_main | exact GlobalTheory.CompanionTheory.Ar.PB.FMX.Blocks.blocks_main | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.FMX.Blocks.blocks_main <;> assumption)
end _root_.GlobalTheory.T
