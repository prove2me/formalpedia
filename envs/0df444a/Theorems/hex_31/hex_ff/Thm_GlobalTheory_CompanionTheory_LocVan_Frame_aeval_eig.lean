-- Prove2me | Theorems.hex_31.hex_ff.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_aeval_eig
-- name    : GlobalTheory.CompanionTheory.LocVan.Frame.aeval_eig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:06.132217+00:00
-- url     : https://prove2.me/theorems/31ff7580-6ee4-5015-88ef-5a3c4657029f
-- title:
--   Frame: aeval eig
-- statement:
--   The Frame construction uses the aeval eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L90-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L90-L102

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.Frame.aeval_eig (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (c : ℂ) (h : A *ᵥ v = c • v)
    (q : Polynomial ℂ) : (Polynomial.aeval A q) *ᵥ v = q.eval c • v := by sorry
