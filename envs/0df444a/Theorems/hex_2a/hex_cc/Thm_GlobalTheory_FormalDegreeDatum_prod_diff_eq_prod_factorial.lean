-- Prove2me | Theorems.hex_2a.hex_cc.Thm_GlobalTheory_FormalDegreeDatum_prod_diff_eq_prod_factorial
-- name    : GlobalTheory.FormalDegreeDatum.prod_diff_eq_prod_factorial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:31:32.539316+00:00
-- url     : https://prove2.me/theorems/2accd5e7-1a25-5a0a-9c99-af50a34e314b
-- title:
--   Formal Degree Datum: prod diff eq prod factorial
-- statement:
--   The Formal Degree Datum construction uses the prod diff eq prod factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdDiffEqProdFactorial.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdDiffEqProdFactorial.lean#L9-L20

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdDiffEqProdFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.FormalDegreeDatum

theorem GlobalTheory.FormalDegreeDatum.prod_diff_eq_prod_factorial (n : ℕ) :
    (∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b), (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))) =
      ∏ i ∈ Finset.range n, (i.factorial : ℝ) := by sorry
