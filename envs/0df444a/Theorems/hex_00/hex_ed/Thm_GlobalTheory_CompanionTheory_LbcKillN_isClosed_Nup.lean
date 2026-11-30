-- Prove2me | Theorems.hex_00.hex_ed.Thm_GlobalTheory_CompanionTheory_LbcKillN_isClosed_Nup
-- name    : GlobalTheory.CompanionTheory.LbcKillN.isClosed_Nup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:03:35.399722+00:00
-- url     : https://prove2.me/theorems/00ed40e3-964e-557b-b648-c4cad4f068aa
-- title:
--   Lbc Kill N: is Closed Nup
-- statement:
--   The Lbc Kill N construction uses the is Closed Nup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L251-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L251-L273

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbcKillN
open PositivityTheory.Lbc

theorem GlobalTheory.CompanionTheory.LbcKillN.isClosed_Nup {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (N : ℕ) : IsClosed (Nup k N : Set (GL (Fin N) k)) := by sorry
