-- Prove2me | Theorems.hex_1a.hex_e1.Thm_GlobalTheory_CompanionTheory_HeckeEigenspaces_exists_heckeOp
-- name    : GlobalTheory.CompanionTheory.HeckeEigenspaces.exists_heckeOp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:53:30.318623+00:00
-- url     : https://prove2.me/theorems/1ae1453f-e9f6-53bd-bb29-36949e22b0db
-- title:
--   Hecke Eigenspaces: exists hecke Op
-- statement:
--   The Hecke Eigenspaces construction uses the exists hecke Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeEigenfunctionsClosed.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeEigenfunctionsClosed.lean#L24-L34

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_7d.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeEigenfunctionsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.LFun Formalism.UG Formalism.L2.Host PositivityTheory.jumpWindows
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeEigenspaces
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.HeckeEigenspaces.exists_heckeOp (w : Pl E) {h : GL (Fin a) (w.adicCompletion E) → ℂ} (hh : h ∈ Hecke ℂ (KGL w a)) :
    ∃ T : XB E a →L[ℂ] XB E a, (∀ x, heckeVec (repW a w) (KGL w a) h x = T x) ∧
      ∀ A : XB E a →L[ℂ] XB E a, (∀ u, Commute A (Rt E a (fl a w u))) → Commute A T := by sorry
