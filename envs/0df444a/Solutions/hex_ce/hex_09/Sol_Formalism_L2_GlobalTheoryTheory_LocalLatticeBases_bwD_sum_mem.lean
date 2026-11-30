-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:06:08.57494+00:00
-- url     : https://prove2.me/submissions/bdabaa60-9676-4d77-b92b-d42f702c79bd

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Theorems.hex_05.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_prod_eq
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {ι : Type} [DecidableEq ι] (s : Finset ι) (X : ι → Matrix (Fin r) (Fin r) ℂ)
    (h1 : ∀ i ∈ s, 1 + X i ∈ bwA_EO O r) (h0 : ∀ i ∈ s, ∀ i' ∈ s, X i * X i' = 0) :
    1 + ∑ i ∈ s, X i ∈ bwA_EO O r := by
  revert h1 h0
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    rw [Finset.sum_empty, add_zero]
    exact one_mem _
  · intro a s ha ih h1 h0
    rw [bwD_prod_eq s X a ha h0]
    exact mul_mem (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi i' hi' => h0 i (Finset.mem_insert_of_mem hi) i' (Finset.mem_insert_of_mem hi')))
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
