-- Prove2me | Theorems.hex_36.hex_82.Thm_GlobalTheory_CharPair_SecondBlockS_pair_X_pderiv
-- name    : GlobalTheory.CharPair.SecondBlockS.pair_X_pderiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:08:44.813306+00:00
-- url     : https://prove2.me/theorems/3682575f-b77c-558f-8b80-2a5077c13779
-- title:
--   Second Block S: pair X pderiv
-- statement:
--   The Second Block S construction uses the pair X pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L25-L27

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_be.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowDerivationChainRule_DetDer
import Definitions.hex_8b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointLowerBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.DefLift.BilFischer
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.SecondBlockS

theorem GlobalTheory.CharPair.SecondBlockS.pair_X_pderiv {σ : Type} [Fintype σ] (f g : MvPolynomial σ ℂ) (u v : σ) :
    pair (X u * pderiv v f) g = pair f (X v * pderiv u g) := by sorry
