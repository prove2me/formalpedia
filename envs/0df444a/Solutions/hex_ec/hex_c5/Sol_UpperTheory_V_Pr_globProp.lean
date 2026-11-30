-- Prove2me | solution 1 for UpperTheory.V.Pr.globProp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:33:00.683379+00:00
-- url     : https://prove2.me/submissions/63412c17-f324-4f73-88af-fb5e93e505ae

import Definitions.hex_96.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FlipTwoThree
import Definitions.hex_4f.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GlobProp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Pr
theorem _root_.solution :
    UpperTheory.V.Pr.GlobProp := by
  intro X _ _ M hM
  classical
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)
  have key : ∀ Y, M.CompI Y → Y ⊆ M.Good := by
    by_contra hne
    push_neg at hne
    obtain ⟨Yb, hYb, hYbn⟩ := hne
    set G : Set X := ⋃ Y ∈ {Y | M.CompI Y ∧ Y ⊆ M.Good}, Y with hG
    set B : Set X := ⋃ Y ∈ {Y | M.CompI Y ∧ ¬ Y ⊆ M.Good}, Y with hB
    have hGc : IsClosed G :=
      (hfin.subset (fun Y hY => hY.1.1)).isClosed_biUnion
        (fun Y hY => isClosed_of_mem_irreducibleComponents Y hY.1.1)
    have hBc : IsClosed B :=
      (hfin.subset (fun Y hY => hY.1.1)).isClosed_biUnion
        (fun Y hY => isClosed_of_mem_irreducibleComponents Y hY.1.1)
    have hcov : M.Core ⊆ G ∪ B := by
      intro x hx
      have h1 : x ∈ closure (M.Cl \ M.EE) := hM.dense hx
      have h2 : M.Cl \ M.EE ⊆ G ∪ B := by
        intro y hy
        obtain ⟨Y, hY, hyY⟩ := hM.off y hy
        by_cases hg : Y ⊆ M.Good
        · exact Or.inl (Set.mem_biUnion (show Y ∈ {Y | M.CompI Y ∧ Y ⊆ M.Good} from ⟨hY, hg⟩) hyY)
        · exact Or.inr (Set.mem_biUnion (show Y ∈ {Y | M.CompI Y ∧ ¬ Y ⊆ M.Good} from ⟨hY, hg⟩) hyY)
      exact (hGc.union hBc).closure_subset_iff.mpr h2 h1
    obtain ⟨Ys, hYs, hYsg⟩ := hM.seed
    have hG' : (M.Core ∩ G).Nonempty := by
      obtain ⟨x, hxY, hxC⟩ := hM.meets Ys hYs
      exact ⟨x, hxC, Set.mem_biUnion (show Ys ∈ {Y | M.CompI Y ∧ Y ⊆ M.Good} from ⟨hYs, hYsg⟩) hxY⟩
    have hB' : (M.Core ∩ B).Nonempty := by
      obtain ⟨x, hxY, hxC⟩ := hM.meets Yb hYb
      exact ⟨x, hxC, Set.mem_biUnion (show Yb ∈ {Y | M.CompI Y ∧ ¬ Y ⊆ M.Good} from ⟨hYb, hYbn⟩) hxY⟩
    obtain ⟨x, hxC, hxG, hxB⟩ := isPreconnected_closed_iff.mp hM.conn G B hGc hBc hcov hG' hB'
    obtain ⟨z, hzGB, hzCl⟩ := hM.jac (G ∩ B) (hGc.inter hBc) ⟨x, ⟨hxG, hxB⟩, hxC⟩
    rw [hG, hB] at hzGB
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop] at hzGB
    obtain ⟨⟨Y, ⟨hY, hYg⟩, hzY⟩, ⟨Y', ⟨hY', hY'n⟩, hzY'⟩⟩ := hzGB
    exact hY'n (hM.loc z hzCl Y Y' hY hY' hzY hzY' hYg)
  intro x hx
  exact key (irreducibleComponent x)
    ⟨irreducibleComponent_mem_irreducibleComponents x, ⟨x, mem_irreducibleComponent, hx⟩⟩
    mem_irreducibleComponent
end UpperTheory.V.Pr
