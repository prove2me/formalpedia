-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.example_good_depth_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:25:02.671813+00:00
-- url     : https://prove2.me/submissions/8c1dc666-38bd-4ebf-a7d7-ad56b169879c

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_b1.hex_e0.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsWeightedConditional
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_1c.hex_f4.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsGlobalForm
import Definitions.hex_e0.hex_1a.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_AbsorbLocalConditions
import Definitions.hex_6b.hex_b5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ErrSum
import Definitions.hex_91.hex_8e.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_UnipotentNumeric
import Definitions.hex_59.hex_d9.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_AbsorbLocalConditionsOfExact
import Definitions.hex_b7.hex_35.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondComplementParameterBounds
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Theorems.hex_e2.hex_37.Thm_Formalism_L2_Indef_Tree_example_b_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable (K)
variable {K} (v0 : InfinitePlace K) (Tw0 : Finset (HeightOneSpectrum (𝓞 K)))
variable (h3 : ∀ w ∈ Tw0, plc w = 3)
include h3
omit h3
variable (h5 : ∀ w ∈ Tw0, plc w = 5)
include h5
namespace Formalism.L2.Indef.Tree
theorem _root_.solution (F E : ℝ) : LeafDepthGood (exampleConstants K v0 F E) (exampleObject K v0 Tw0) := by
  refine ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun Q _ => ?_, fun Q _ => ?_, ?_⟩
  · show ∑ p ∈ Q, (0 : ℝ) * Real.log (p : ℝ) ≤ 1 / 1
    simp
  · show (0 : ℝ) * ∑ p ∈ Q, (0 : ℝ) * Real.log (p : ℝ) ≤ 1 * (1 * (exampleObject K v0 Tw0).b)
    rw [zero_mul]
    linarith [example_b_ge v0 Tw0]
  · intro w hw hn j
    exfalso
    exact hn (Or.inr (Or.inr (Or.inr (Or.inl (h5 w hw)))))
end Formalism.L2.Indef.Tree
