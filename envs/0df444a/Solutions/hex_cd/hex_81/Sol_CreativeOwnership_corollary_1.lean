-- Prove2me | solution 1 for CreativeOwnership.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:53:30.605663+00:00
-- url     : https://prove2.me/submissions/7b556a5a-a719-42b3-804d-0ba84f73e4ed

import Mathlib
import Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible

open CreativeOwnership

theorem solution {d : ℕ} (g : Generator (Creation d)) (hg : IsConvexValued g)
    (C : Set (Creation d)) (hC : ((d + 2 : ℕ) : ℕ∞) ≤ C.encard) :
    (permissibleSet g C).Nonempty := by
  classical
  obtain ⟨s, hsC, hs⟩ := Set.exists_subset_encard_eq hC
  have hsfin : s.Finite := Set.finite_of_encard_eq_coe hs
  haveI : Fintype s := hsfin.fintype
  let f : s → Creation d := Subtype.val
  have hcard : Fintype.card s = d + 2 := by
    have h := Set.encard_eq_coe_toFinset_card s
    rw [hs] at h
    simp only [Set.toFinset_card] at h
    exact_mod_cast h.symm
  have hnot : ¬ AffineIndependent ℝ f := by
    intro h
    have h2 := h.card_le_finrank_succ
    rw [hcard] at h2
    have h3 := Submodule.finrank_le (vectorSpan ℝ (Set.range f))
    rw [finrank_euclideanSpace_fin] at h3
    omega
  obtain ⟨I, x, hx1, hx2⟩ := Convex.radon_partition hnot
  -- any subset of C avoiding c lies in g (C \ {c}), a convex set
  have key : ∀ (J : Set s) (T : Set (Creation d)), f '' J ⊆ T → convexHull ℝ (f '' J) ⊆ g T := by
    intro J T hJ
    exact convexHull_min (hJ.trans (g.le_closure T)) (hg T)
  refine ⟨x, ?_, ?_⟩
  · exact key I C (by rintro _ ⟨y, -, rfl⟩; exact hsC y.2) hx1
  · simp only [Set.mem_iInter, cPermissibleSet]
    intro c hc
    by_cases hcI : c ∈ f '' I
    · apply key Iᶜ (C \ {c}) _ hx2
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨hsC y.2, ?_⟩
      rintro (h : f y = c)
      obtain ⟨z, hz, hzc⟩ := hcI
      have : z = y := Subtype.ext (hzc.trans h.symm)
      exact hy (this ▸ hz)
    · apply key I (C \ {c}) _ hx1
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨hsC y.2, ?_⟩
      rintro (h : f y = c)
      exact hcI ⟨y, hy, h⟩
