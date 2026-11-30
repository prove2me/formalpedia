-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.supFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:35:06.646131+00:00
-- url     : https://prove2.me/submissions/5708cede-ee67-40de-91ef-1956457fea75

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Theorems.hex_56.hex_79.Thm_GlobalTheory_TwAll_Model_span_bsup_of_supBdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.SupLaw GlobalTheory.SupLaw.Model
open GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable (D : D7)
variable (A : ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i))
  (s : ∀ i : D.ntw.Tw, ℕ → KK D i)
namespace GlobalTheory.SupLaw.Model
theorem _root_.solution : SupFull (rec D A s) := fun i hi j hj b =>
  ⟨by
    change (LinearMap.range (intF D i j)).FG
    rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top,
   span_bsup_of_supBdd (D := rec D A s) (th D A s) (fun i _ j _ b f _ =>
    ⟨∑ y, ‖D.nth.iC i (f y)‖, trivial, fun y => Finset.single_le_sum (f := fun y => ‖D.nth.iC i (f y)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ y)⟩) i hi j hj b⟩
end GlobalTheory.SupLaw.Model
