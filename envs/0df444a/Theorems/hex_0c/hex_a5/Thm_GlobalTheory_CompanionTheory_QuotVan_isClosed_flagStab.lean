-- Prove2me | Theorems.hex_0c.hex_a5.Thm_GlobalTheory_CompanionTheory_QuotVan_isClosed_flagStab
-- name    : GlobalTheory.CompanionTheory.QuotVan.isClosed_flagStab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:50:39.999329+00:00
-- url     : https://prove2.me/theorems/0ca57fca-441f-555b-b877-a3c92598c31c
-- title:
--   Quot Van: is Closed flag Stab
-- statement:
--   The Quot Van construction uses the is Closed flag Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMemUniRad.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMemUniRad.lean#L83-L85

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.CompanionTheory.QuotVan.isClosed_flagStab (A B : Submodule ℂ (Fin n → ℂ)) :
    IsClosed (flagStab A B : Set (GL (Fin n) ℂ)) := by sorry
