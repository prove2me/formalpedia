-- Prove2me | solution 3 for CompanionTheory.D.gk.HwAlg.gen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:45:46.366998+00:00
-- url     : https://prove2.me/submissions/68f41ad1-47f1-4840-b6d9-ec2fbe69cba8

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_c5.hex_e6.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_EqSmulOfWeight
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_16.hex_e8.Thm_CompanionTheory_D_gk_HwAlg_self_mem
import Theorems.hex_02.hex_a1.Thm_CompanionTheory_D_gk_HwAlg_lower_mem
import Theorems.hex_8a.hex_4f.Thm_CompanionTheory_D_gk_HwAlg_comm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons

set_option autoImplicit false
open Formalism.REAL Formalism.FourierDecayAlt.Qr
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HwAlg
variable {U : Type} [AddCommGroup U] [Module ℂ U] {n : ℕ}
variable {F : Fin n → Fin n → Module.End ℂ U} {ν : Fin n → ℂ} {w : U}
namespace CompanionTheory.D.gk.HwAlg
theorem _root_.solution (hF : GlRel F) (hw : IsHW F ν w) :
    ∀ (l : List (Fin n × Fin n)), Lower l → ∀ i j, F i j (word F l w) ∈ lowSpan F w := by
  intro l
  induction l with
  | nil =>
    intro _ i j
    simp only [word_nil, Module.End.one_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hw.2 i j h]; exact Submodule.zero_mem _
    · rw [hw.1 i]; exact Submodule.smul_mem _ _ (self_mem F w)
    · exact lower_mem F w h (self_mem F w)
  | cons p l ih =>
    intro hl i j
    have hl' : Lower l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hp : p.2 < p.1 := hl p (by simp)
    rw [word_cons, Module.End.mul_apply, comm_apply hF]
    refine Submodule.add_mem _ (lower_mem F w hp (ih hl' i j)) (Submodule.sub_mem _ ?_ ?_)
    · split_ifs
      · exact ih hl' _ _
      · exact Submodule.zero_mem _
    · split_ifs
      · exact ih hl' _ _
      · exact Submodule.zero_mem _
end CompanionTheory.D.gk.HwAlg
