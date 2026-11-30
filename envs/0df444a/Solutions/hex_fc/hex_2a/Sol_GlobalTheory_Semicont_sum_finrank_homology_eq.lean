-- Prove2me | solution 1 for GlobalTheory.Semicont.sum_finrank_homology_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:40.600563+00:00
-- url     : https://prove2.me/submissions/eefbebce-988f-4453-9632-0cf0d4b14fd0

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_2a.hex_35.Thm_GlobalTheory_Semicont_nonempty_homology_equiv
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
open CategoryTheory Limits
universe v u₁ u₂
namespace GlobalTheory.Semicont
theorem _root_.solution {k : Type u₁} [Field k] {ι : Type*} {c : ComplexShape ι}
    [c.EulerCharSigns] (K : HomologicalComplex (ModuleCat.{v} k) c)
    [∀ i, Module.Finite k (K.X i)] (s : Finset ι) (hs : ∀ i ∉ s, IsZero (K.X i)) :
    ∑ i ∈ s, (c.χ i : ℤ) * finrank k (K.homology i) = ∑ i ∈ s, (c.χ i : ℤ) * finrank k (K.X i) := by
  let r : ι → ι → ℕ := fun i j => finrank k (LinearMap.range (K.d i j).hom)
  have hr : ∀ i j, r i j ≠ 0 → c.Rel i j ∧ i ∈ s ∧ j ∈ s := by
    intro i j h
    have hd : K.d i j ≠ 0 := fun h0 => h (by simp [r, h0])
    refine ⟨?_, ?_, ?_⟩ <;> by_contra h'
    exacts [hd (K.shape i j h'), hd ((hs i h').eq_of_src _ _), hd ((hs j h').eq_of_tgt _ _)]
  have hx : ∀ i, finrank k (K.homology i) + r (c.prev i) i + r i (c.next i) = finrank k (K.X i) := by
    intro i
    obtain ⟨e⟩ := nonempty_homology_equiv (K.sc i)
    have : Module.Finite k (K.sc i).X₂ := inferInstanceAs (Module.Finite k (K.X i))
    have h := finrank_homology_add_finrank_range (K.sc i).f.hom (K.sc i).g.hom
      (congrArg ModuleCat.Hom.hom (K.sc i).zero)
    rw [← e.finrank_eq] at h
    exact h
  have hsum : ∑ i ∈ s, (c.χ i : ℤ) * r i (c.next i) =
      ∑ j ∈ s, -((c.χ j : ℤ) * r (c.prev j) j) := by
    have h1 : ∀ i, (c.χ i : ℤ) * r i (c.next i) ≠ 0 → r i (c.next i) ≠ 0 := fun i h h0 =>
      h (by simp [h0])
    refine Finset.sum_bij_ne_zero (fun i _ _ => c.next i) (fun i _ h => (hr _ _ (h1 i h)).2.2)
      (fun i _ h i' _ h' e => c.prev_eq (hr _ _ (h1 i h)).1 (e ▸ (hr _ _ (h1 i' h')).1))
      (fun j _ h => ?_) (fun i _ h => ?_)
    · have h2 : r (c.prev j) j ≠ 0 := fun h0 => h (by simp [h0])
      have h3 := c.next_eq' (hr _ _ h2).1
      exact ⟨c.prev j, (hr _ _ h2).2.1, by simpa [h3] using h2, h3⟩
    · have h2 := (hr _ _ (h1 i h)).1
      rw [c.prev_eq' h2, c.χ_next h2]
      simp
  simp only [← hx, Nat.cast_add, mul_add, Finset.sum_add_distrib, hsum, Finset.sum_neg_distrib]
  ring
end GlobalTheory.Semicont
