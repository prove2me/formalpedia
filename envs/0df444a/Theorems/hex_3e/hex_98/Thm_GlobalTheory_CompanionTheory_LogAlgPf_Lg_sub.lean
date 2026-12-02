-- Prove2me | Theorems.hex_3e.hex_98.Thm_GlobalTheory_CompanionTheory_LogAlgPf_Lg_sub
-- name    : GlobalTheory.CompanionTheory.LogAlgPf.Lg_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:01.424158+00:00
-- url     : https://prove2.me/theorems/3e9887fb-817d-58b0-a8ec-dc9098b42598
-- title:
--   Log Alg Pf: Lg sub
-- statement:
--   The Log Alg Pf construction uses the Lg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatDegreeLgLe.lean#L86-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatDegreeLgLe.lean#L86-L100

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]

theorem GlobalTheory.CompanionTheory.LogAlgPf.Lg_sub {T : Subring S} {u : S} (h : DP T u) {N M : ℕ} (hNM : N ≤ M) :
    ∃ c ∈ T, large₂ M u - large₂ N u = (N.factorial : S) * c := by sorry
