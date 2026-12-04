-- Prove2me | Theorems.hex_42.hex_78.Thm_P2M_GlobalTheory_GLq_ResCuspProd_inPar_self__d3c9c46b53d5
-- name    : P2M_GlobalTheory_GLq_ResCuspProd_inPar_self__d3c9c46b53d5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:13:41.125367+00:00
-- url     : https://prove2.me/theorems/4278b118-9afb-549c-a57d-9126f965ed92
-- title:
--   P2 M Global Theory GLq Res Cusp Prod in Par self  d3c9c46b53d5: P2 M Global Theory GLq Res Cusp Prod in Par self  d3c9c46b53d5
-- statement:
--   The P2 M Global Theory GLq Res Cusp Prod in Par self  d3c9c46b53d5 construction uses the P2 M Global Theory GLq Res Cusp Prod in Par self  d3c9c46b53d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionCuspidalProductSumSubset.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionCuspidalProductSumSubset.lean#L31-L31

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_52.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MackeyFormulaHarishChandraRestrictionInductionStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ResCuspProd
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem P2M_GlobalTheory_GLq_ResCuspProd_inPar_self__d3c9c46b53d5 {a : ℕ} (M : Mt g a) : InPar a M := by sorry

alias «GlobalTheory».«GLq».«ResCuspProd».«inPar_self'» := P2M_GlobalTheory_GLq_ResCuspProd_inPar_self__d3c9c46b53d5
