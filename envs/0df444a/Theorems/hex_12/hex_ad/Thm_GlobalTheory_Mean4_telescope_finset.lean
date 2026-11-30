-- Prove2me | Theorems.hex_12.hex_ad.Thm_GlobalTheory_Mean4_telescope_finset
-- name    : GlobalTheory.Mean4.telescope_finset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:11.138022+00:00
-- url     : https://prove2.me/theorems/12add599-0744-511c-8933-43d504b77220
-- title:
--   Mean4: telescope finset
-- statement:
--   The Mean4 construction uses the telescope finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyChangeFormula.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyChangeFormula.lean#L12-L25

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescriptionStatement
import Definitions.hex_10.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyChangeFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.telescope_finset (f : Finset ℕ → ℝ) (d : ℕ → ℝ) (A T : Finset ℕ) (hd : Disjoint A T)
    (h : ∀ p ∈ T, ∀ S : Finset ℕ, f (S.erase p) - f (insert p S) = d p) :
    f A = f (A ∪ T) + ∑ p ∈ T, d p := by sorry
