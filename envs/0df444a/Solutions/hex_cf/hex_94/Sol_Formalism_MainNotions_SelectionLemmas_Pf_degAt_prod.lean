-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.degAt_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:14:23.578432+00:00
-- url     : https://prove2.me/submissions/5a7007eb-d6e2-43d3-80e5-8941bffd3b89

import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_25.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AllowedLettersOfLateRows
import Theorems.hex_ae.hex_d3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_mul
import Theorems.hex_ce.hex_f6.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_one
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ} {x : ι}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {κ : Type} (s : Finset κ) (f : κ → MvPolynomial (ι × Fin n) R) (d : κ → ℕ)
    (h : ∀ i ∈ s, DegAt x (d i) (f i)) : DegAt x (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact degAt_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact degAt_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end Formalism.MainNotions.SelectionLemmas.Pf
