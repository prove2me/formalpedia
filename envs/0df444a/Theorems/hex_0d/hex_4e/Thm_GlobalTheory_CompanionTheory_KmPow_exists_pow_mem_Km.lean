-- Prove2me | Theorems.hex_0d.hex_4e.Thm_GlobalTheory_CompanionTheory_KmPow_exists_pow_mem_Km
-- name    : GlobalTheory.CompanionTheory.KmPow.exists_pow_mem_Km
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:37:32.790037+00:00
-- url     : https://prove2.me/theorems/0d4e4933-60a1-5866-bcc7-a30892cdfe86
-- title:
--   Km Pow: exists pow mem Km
-- statement:
--   The Km Pow construction uses the exists pow mem Km property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeepLevelSubgroupsFiltration.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeepLevelSubgroupsFiltration.lean#L36-L45

import Mathlib
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_7a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepLevelSubgroupsFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KmPow
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.KmPow.exists_pow_mem_Km (N m' : ℕ) {m : ℕ} {x : GL (Fin N) k} (hx : x ∈ Zls.Km k N m) :
    ∃ M : ℕ, 0 < M ∧ x ^ M ∈ Zls.Km k N m' := by sorry
