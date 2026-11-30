-- Prove2me | solution 1 for GlobalTheory.T.minPadicValPowSubOneCoprime_eq_closedFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:03:05.375958+00:00
-- url     : https://prove2.me/submissions/a9d6f593-8b86-4dec-a9e5-419248a1ca39

import Mathlib
import Definitions.hex_3a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinPadicValPowSubOneCoprimeEqClosedFormula
import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_f7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinPadicValPowSubOneCoprimeEqClosedFormulaStatement
import Theorems.hex_a0.hex_63.Thm_GlobalTheory_MinValClosed_mMin_eq_mE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals GlobalTheory.ZetaDenom
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.PairingDivisionLocalBalance.MinVal → ∀ l n : ℕ, l.Prime → 2 ≤ n → Even n → mMin l n = Formalism.PairingDivisionLocalBalance.mE l n := by
  first | exact @GlobalTheory.MinValClosed.mMin_eq_mE | exact GlobalTheory.MinValClosed.mMin_eq_mE | (intros; apply GlobalTheory.MinValClosed.mMin_eq_mE <;> assumption)
end _root_.GlobalTheory.T
