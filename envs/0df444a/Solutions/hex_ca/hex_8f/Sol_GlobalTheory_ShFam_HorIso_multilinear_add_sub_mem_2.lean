-- Prove2me | solution 2 for GlobalTheory.ShFam.HorIso.multilinear_add_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:11:13.030587+00:00
-- url     : https://prove2.me/submissions/b8322d3f-1736-41da-9d48-4632f5d1bfb6

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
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
theorem _root_.solution (F : MultilinearMap R (fun _ : J => L) R) (I : Ideal R) (v w : J → L)
    (hw : ∀ j, w j ∈ I • (⊤ : Submodule R L)) : F (w + v) - F v ∈ I * Ideal.span (Set.range F) := by
  classical
  have key : ∀ (x : J → L) (j : J), x j ∈ I • (⊤ : Submodule R L) →
      F x ∈ I * Ideal.span (Set.range F) := by
    intro x j hx
    have h : ∀ y ∈ I • (⊤ : Submodule R L),
        F (Function.update x j y) ∈ I * Ideal.span (Set.range F) := by
      intro y hy
      refine Submodule.smul_induction_on (p := fun y => F (Function.update x j y) ∈ I * Ideal.span (Set.range F)) hy ?_ ?_
      · intro a ha l _
        rw [F.map_update_smul, smul_eq_mul]
        exact Ideal.mul_mem_mul ha (Ideal.subset_span ⟨_, rfl⟩)
      · intro y z hy hz
        rw [F.map_update_add]; exact add_mem hy hz
    simpa using h (x j) hx
  rw [F.map_add_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset J))]
  simp only [Finset.piecewise_empty, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun s hs => ?_
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hs)
  exact key _ j (by rw [Finset.piecewise_eq_of_mem _ _ _ hj]; exact hw j)
