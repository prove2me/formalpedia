-- Prove2me | Theorems.hex_36.hex_2e.Thm_GlobalTheory_CompanionTheory_LbElem_TorComm_diag_ne_zero
-- name    : GlobalTheory.CompanionTheory.LbElem.TorComm.diag_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:04:22.70854+00:00
-- url     : https://prove2.me/theorems/362e35e7-9983-5f9c-bb2e-5906f4afb1cd
-- title:
--   Tor Comm: diag ne zero
-- statement:
--   The Tor Comm construction uses the diag ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalTorusCommutative.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalTorusCommutative.lean#L43-L56

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_a8.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.TorComm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LbElem.TorComm.diag_ne_zero {N : ℕ} (x : GL (Fin N) k)
    (h : ∀ i j : Fin N, i ≠ j → (x : Matrix (Fin N) (Fin N) k) i j = 0) (i : Fin N) :
    (x : Matrix (Fin N) (Fin N) k) i i ≠ 0 := by sorry
