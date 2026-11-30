-- Prove2me | Theorems.hex_1a.hex_b1.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_aeval_stable
-- name    : GlobalTheory.CompanionTheory.LocVan.Frame.aeval_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:10.098347+00:00
-- url     : https://prove2.me/theorems/1ab133f3-fd4d-5888-83b5-ed6a5ef32850
-- title:
--   Frame: aeval stable
-- statement:
--   The Frame construction uses the aeval stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L104-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L104-L123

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

theorem GlobalTheory.CompanionTheory.LocVan.Frame.aeval_stable (A : Matrix (Fin n) (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ))
    (h : ∀ x ∈ W, A *ᵥ x ∈ W) (q : Polynomial ℂ) : ∀ x ∈ W, (Polynomial.aeval A q) *ᵥ x ∈ W := by sorry
