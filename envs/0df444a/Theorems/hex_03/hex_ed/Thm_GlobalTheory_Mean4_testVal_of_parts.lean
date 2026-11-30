-- Prove2me | Theorems.hex_03.hex_ed.Thm_GlobalTheory_Mean4_testVal_of_parts
-- name    : GlobalTheory.Mean4.testVal_of_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:48:53.470998+00:00
-- url     : https://prove2.me/theorems/03edf791-1e96-5104-82ec-1c2485c70cf5
-- title:
--   Mean4: test Val of parts
-- statement:
--   The Mean4 construction uses the test Val of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqEmptyAddSumOfPrimeIncrements.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqEmptyAddSumOfPrimeIncrements.lean#L31-L45

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_fd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqEmptyAddSumOfPrimeIncrements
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

theorem GlobalTheory.Mean4.testVal_of_parts : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), ∀ (Sg : Finset ℕ → ℝ → ℝ) (BC r : ℝ), LimFam Φ → (∀ B : ℝ, 2 ≤ B → ∀ᶠ R in atTop, Y.arDeg (setB Y B) R (testF Y) = Y.vol * BC + Sg (setB Y B) R) → hh (testF Y) = BC - testI Y → Tendsto (Sg ∅) atTop (𝓝 (-2 * r * Y.vol * testI Y)) → (∀ (T : Finset ℕ) (p : ℕ) (R : ℝ), p.Prime → p ∉ T → (∀ q ∈ T, q.Prime) → Sg (insert p T) R - Sg T R = (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1) * (2 * Y.vol * testI Y)) → TestVal Φ hh r := by sorry
