-- Prove2me | Theorems.hex_44.hex_2a.Thm_GlobalTheory_MeanOne_lower_at
-- name    : GlobalTheory.MeanOne.lower_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:00:03.700482+00:00
-- url     : https://prove2.me/theorems/442acd79-268c-51f3-9bfd-0a4a6eee42d7
-- title:
--   Mean One: lower at
-- statement:
--   The Mean One construction uses the lower at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqualitySlopeMean.lean#L236-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqualitySlopeMean.lean#L236-L339

import Mathlib
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfInputs
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
import Definitions.hex_10.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyChangeFormula
import Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundFromExactAsymptotic
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
import Definitions.hex_4f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMean
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory.CovHt (DeRhamMinusHodgeTateGoodPrimesAt DeRhamHodgeTateDifferenceKilledAt)
noncomputable section
open GlobalTheory GlobalTheory.MeanOne

theorem GlobalTheory.MeanOne.lower_at : ∀ r Cf C5 : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (Y : ShimX D.what₂.Tau), 2 < D.R.f * (Y.N - 1) → Propor Y → TailWeakAt Y C5 → FewBad Y → ∀ (A : SlopeTestRemainingChoices Y) (Φ : ℝ → Fn Y) (hh : Fn Y), Degrees A → FlagHt D.what₂.Tau _ hh → FlatVal A Φ → FlatBd Y Cf → TestVal Φ hh r → (∀ B₀ : ℝ, 2 ≤ B₀ → ∃ a b : ℝ, ExactAt Φ hh B₀ a b) → Lower Φ C := by sorry
