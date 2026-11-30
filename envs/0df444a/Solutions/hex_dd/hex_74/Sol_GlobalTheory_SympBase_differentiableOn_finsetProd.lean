-- Prove2me | solution 1 for GlobalTheory.SympBase.differentiableOn_finsetProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:05:39.22519+00:00
-- url     : https://prove2.me/submissions/faa63e3a-6e39-4b3b-ba88-921f8a6ccd05

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.SympBase
theorem _root_.solution {ι : Type} (u : Finset ι) (f : ι → E → ℂ) {s : Set E}
    (h : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun b => ∏ i ∈ u, f i b) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using differentiableOn_const (1 : ℂ)
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end GlobalTheory.SympBase
