-- Prove2me | Theorems.hex_42.hex_60.Thm_GlobalTheory_CompanionTheory_ParIndReindex_mem_unipRad_reindex
-- name    : GlobalTheory.CompanionTheory.ParIndReindex.mem_unipRad_reindex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:46.557138+00:00
-- url     : https://prove2.me/theorems/42601712-e047-5363-a9cc-1daacdf672f6
-- title:
--   Par Ind Reindex: mem unip Rad reindex
-- statement:
--   The Par Ind Reindex construction uses the mem unip Rad reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InductionReindexEquiv.lean#L145-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InductionReindexEquiv.lean#L145-L161

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_93.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IrreducibleSmoothAdmissibleGL
import Definitions.hex_69.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InductionReindexEquiv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.CompanionTheory.SmGLBridge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParIndReindex
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} [Fintype α] [LinearOrder α] [Fintype n] [DecidableEq n]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {N : ℕ}

theorem GlobalTheory.CompanionTheory.ParIndReindex.mem_unipRad_reindex (e : (Σ i, m i) ≃ n) (ι : n ≃ Fin N) (g : GL n k) :
    g ∈ unipRad k e ↔ glReindex ι g ∈ unipRad k (e.trans ι) := by sorry
