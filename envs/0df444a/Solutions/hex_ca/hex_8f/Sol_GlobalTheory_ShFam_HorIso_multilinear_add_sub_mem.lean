-- Prove2me | solution 1 for GlobalTheory.ShFam.HorIso.multilinear_add_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:50:13.672798+00:00
-- url     : https://prove2.me/submissions/95dbe704-d0af-4db5-bde3-166c505b24c8

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HorIso
variable {R L J : Type} [CommRing R] [AddCommGroup L] [Module R L] [Fintype J] [DecidableEq J]
namespace GlobalTheory.ShFam.HorIso
theorem _root_.solution (F : MultilinearMap R (fun _ : J => L) R) (I : Ideal R) (v w : J → L)
    (hw : ∀ j, w j ∈ I • (⊤ : Submodule R L)) : F (w + v) - F v ∈ I * Ideal.span (Set.range F) := by
  have key : ∀ (y : J → L) (j : J) (z : L), z ∈ I • (⊤ : Submodule R L) →
      F (Function.update y j z) ∈ I * Ideal.span (Set.range F) := by
    intro y j z hz
    refine Submodule.smul_induction_on hz (fun r hr t _ => ?_) (fun a b ha hb => ?_)
    · rw [F.map_update_smul, smul_eq_mul]
      exact Ideal.mul_mem_mul hr (Ideal.subset_span ⟨_, rfl⟩)
    · rw [F.map_update_add]
      exact add_mem ha hb
  rw [F.map_add_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), Finset.piecewise_empty, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun s hs => ?_
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hs)
  have := key (s.piecewise w v) j (w j) (hw j)
  rwa [← Finset.piecewise_eq_of_mem s w v hj, Function.update_eq_self] at this
end GlobalTheory.ShFam.HorIso
