-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.iSup_basicOpen_eval
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:28:48.794337+00:00
-- url     : https://prove2.me/submissions/5bfc41e3-aec0-48b0-8a22-5cd40df06a93

import Mathlib
import Definitions.hex_5c.hex_70.Def_WeilConjectures_TraceFormula_ProjMu

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.iSup_basicOpen_eval`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Evaluations of a polynomial at many points cover -/
theorem _root_.solution {T : Scheme.{0}} {V : T.Opens} {n : ℕ} (v : Fin (n + 1) → Γ(T, V))
    (hv : ⨆ j, T.basicOpen (v j) = V) (lam : Fin (n + 2) → Γ(T, V))
    (hlam : ∀ s t, s ≠ t → IsUnit (lam s - lam t)) :
    ⨆ t, T.basicOpen ((vecPoly v).eval (lam t)) = V := by
  refine le_antisymm (iSup_le fun t ↦ T.basicOpen_le _) ?_
  intro x hx
  let φ : Γ(T, V) →+* IsLocalRing.ResidueField (T.presheaf.stalk x) :=
    (IsLocalRing.residue _).comp (T.presheaf.germ V x hx).hom
  have hmem : ∀ s : Γ(T, V), φ s ≠ 0 → x ∈ T.basicOpen s := by
    intro s hs
    rw [Scheme.mem_basicOpen _ _ x hx]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hs
  have hmem' : ∀ s : Γ(T, V), x ∈ T.basicOpen s → φ s ≠ 0 := by
    intro s hs
    rw [Scheme.mem_basicOpen _ _ x hx] at hs
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hs
  have hx' : x ∈ ⨆ j, T.basicOpen (v j) := by rw [hv]; exact hx
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hx'
  have hP : (vecPoly v).map φ ≠ 0 := by
    rw [map_vecPoly]
    exact vecPoly_ne_zero (j := j) (hmem' _ hj)
  by_contra hcon
  have hroot : ∀ t, ((vecPoly v).map φ).IsRoot (φ (lam t)) := by
    intro t
    by_contra h
    apply hcon
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨t, hmem _ ?_⟩
    rwa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at h
  have hinj : Function.Injective (fun t ↦ φ (lam t)) := by
    intro s t hst
    by_contra hne
    have h := (hlam s t hne).map φ
    rw [map_sub, sub_eq_zero.2 hst] at h
    exact not_isUnit_zero h
  classical
  have hcard := Polynomial.card_le_degree_of_subset_roots
    (Z := (Finset.univ : Finset (Fin (n + 2))).image (fun t ↦ φ (lam t))) (p := (vecPoly v).map φ) (by
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨t, -, rfl⟩ := hz
      exact (Polynomial.mem_roots hP).2 (hroot t))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  have := (Polynomial.natDegree_map_le (f := φ) (p := vecPoly v)).trans (natDegree_vecPoly_le v)
  omega

variable {R : Type} [CommRing R]

variable {N : ℕ}

end WeilConjectures.TraceFormula.Proj
end

end
