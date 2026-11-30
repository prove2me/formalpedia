-- Prove2me | Theorems.hex_47.hex_36.Thm_GlobalTheory_CompanionTheory_GxSplit_gx_split
-- name    : GlobalTheory.CompanionTheory.GxSplit.gx_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:00:29.550671+00:00
-- url     : https://prove2.me/theorems/4736629b-d6e5-57ad-bdc6-bcfdb0a3a307
-- title:
--   Gx Split: gx split
-- statement:
--   The Gx Split construction uses the gx split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricUnipotentTimesKernel.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricUnipotentTimesKernel.lean#L30-L35

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_9a.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricUnipotentTimesKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GxSplit
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology

theorem GlobalTheory.CompanionTheory.GxSplit.gx_split : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), ∀ g ∈ Gx k e,
    ∃ u ∈ unipRad k e ⊓ KO k (Fin n), ∃ h ∈ KOne k (Fin n), g = u * h := by sorry
