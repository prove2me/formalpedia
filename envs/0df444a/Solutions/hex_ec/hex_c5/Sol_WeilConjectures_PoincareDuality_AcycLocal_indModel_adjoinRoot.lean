-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.indModel_adjoinRoot
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:39:23.432494+00:00
-- url     : https://prove2.me/submissions/b6e21032-b4e7-458b-8c5b-48aeb52fdedd

import Mathlib
import Definitions.hex_e5.hex_bf.Def_WeilConjectures_PoincareDuality_AcycLocalUnits
import Theorems.hex_29.hex_5a.Thm_WeilConjectures_PoincareDuality_Normalization_indEtale_adjoinRoot

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.indModel_adjoinRoot`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.PoincareDuality.Normalization

section Descent

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

end Descent

section Radicial

variable {A : Type}
  [CommRing A]
  (B : Type)
  [CommRing B]
  [Algebra A B]
  {K : Type}
  [Field K]
  (K₁ : Type)
  [Field K₁]
  [Algebra K K₁]

end Radicial

section Origin

/-- Ind-étale models are stable under adjoining a root -/
theorem _root_.solution {B : Type} [CommRing B] (hB : IndModel B) (g : Polynomial B)
    (hg : g.Monic) : IndModel (AdjoinRoot g) := by
  classical
  obtain ⟨hBn, k, hk, R₀, hR₀, hkR₀, hft, hR₀B, hind⟩ := hB
  obtain ⟨R', hR'r, hR'a, hR'e, f', hf'⟩ := hind (Finset.range (g.natDegree + 1) |>.image g.coeff)
  have hl : g ∈ Polynomial.lifts f'.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m
    by_cases h : g.coeff m = 0
    · rw [h]; exact ⟨0, map_zero _⟩
    · have hm : m ∈ Finset.range (g.natDegree + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero h))
      obtain ⟨r, hr⟩ := (AlgHom.mem_range f').1 (hf' _ (Finset.mem_image_of_mem _ hm))
      exact ⟨r, hr⟩
  obtain ⟨g', hg'map, -, hg'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hg
  letI : Algebra R' B := f'.toRingHom.toAlgebra
  have hind' : IndEtale R' B := indEtale_of_stage hind f'
  letI : Algebra k R' := ((algebraMap R₀ R').comp (algebraMap k R₀)).toAlgebra
  haveI : IsScalarTower k R₀ R' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : Algebra.FiniteType k R' := Algebra.FiniteType.trans (S := R₀) hft inferInstance
  haveI : Module.Finite R' (AdjoinRoot g') :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hg'm).basis
  haveI : Algebra.FiniteType k (AdjoinRoot g') :=
    Algebra.FiniteType.trans (S := R') inferInstance inferInstance
  have hgmap : g'.map (algebraMap R' B) = g := hg'map
  subst hgmap
  exact ⟨inferInstanceAs (IsNoetherianRing (Polynomial B ⧸ _)), k, hk, AdjoinRoot g', inferInstance,
    inferInstance, inferInstance, (adjoinRootMap (A := B) g').toAlgebra, indEtale_adjoinRoot hind' g'⟩

variable (ℓ : ℕ)
  [Fact ℓ.Prime]
  {A : Type}
  [CommRing A]
  [HenselianLocalRing A]
  [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A]
  {K : Type}
  [Field K]
  [IsSepClosed K]
  (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

end Origin

end WeilConjectures.PoincareDuality.AcycLocal
end

end
