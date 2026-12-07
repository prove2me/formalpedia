-- Prove2me | Theorems.hex_2a.hex_f6.Thm_GlobalTheory_LowIrr_lowOne_irreducible
-- name    : GlobalTheory.LowIrr.lowOne_irreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:47:34.869392+00:00
-- url     : https://prove2.me/theorems/2af6634d-b071-50fe-acfd-4e731eea2f01
-- title:
--   Low Irr: low One irreducible
-- statement:
--   The Low Irr construction uses the low One irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentIrreducible.lean#L37-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentIrreducible.lean#L37-L92

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_22.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStableDisjoint
import Definitions.hex_30.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JointHighestWeightHarmonicMultiplicityOneCoverin
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
import Definitions.hex_8e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormulaStatement
import Definitions.hex_ab.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishingStatement
import Definitions.hex_35.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighestStatement
import Definitions.hex_04.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleKStableStatement
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.LowIrr
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.LowIrr.lowOne_irreducible : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), P ≤ R → Q ≤ S → 0 < k → 0 < k' → x - Formalism.BasicNotions.TH.cPair R S = k → x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ N : Submodule ℂ (Formalism.BasicNotions.TH.Pol P Q R S), N ≤ GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k') → (∀ Z : Formalism.BasicNotions.TH.Mat R S, Formalism.BasicNotions.TH.IsKC Z → ∀ f ∈ N, Formalism.BasicNotions.TH.fockAct2 P Q R S Z f ∈ N) → N = ⊥ ∨ N = GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k') := by sorry
