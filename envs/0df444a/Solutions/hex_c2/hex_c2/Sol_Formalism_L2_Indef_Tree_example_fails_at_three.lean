-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.example_fails_at_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:45:04.956706+00:00
-- url     : https://prove2.me/submissions/44649017-e255-4b40-8cd8-a02ca7d828f7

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
import Theorems.hex_b5.hex_06.Thm_Formalism_L2_Indef_Tree_example_errOn_eq_two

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
namespace Formalism.L2.Indef.Tree
theorem _root_.solution (w0 : HeightOneSpectrum (𝓞 K)) (h3w : plc w0 = 3) (E : ℝ) (hE : E < 2 * (lw w0 * (ramw w0 : ℝ))) :
    ¬ ({ exampleIndefiniteData K v0 {w0} 0 with err0 := (exampleObject K v0 {w0}).errOn } : IndefData (exampleDf K v0)).ON (exampleConstants K v0 1 E) := by
  intro h
  have h3 := h.2.2 ()
  have he : (exampleObject K v0 {w0}).errOn w0 () = 2 := example_errOn_eq_two v0 {w0} w0 h3w ()
  change ∑ w ∈ ({w0} : Finset (HeightOneSpectrum (𝓞 K))),
      lw w * ((ramw w : ℝ) * (exampleObject K v0 {w0}).errOn w () + (ramw w : ℝ) * 0) ≤ E at h3
  rw [Finset.sum_singleton, he] at h3
  linarith
end Formalism.L2.Indef.Tree
