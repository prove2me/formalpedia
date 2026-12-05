-- Prove2me | solution 1 for WeilConjectures.Etale.flat_adjoinRoot_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:45:24.1599+00:00
-- url     : https://prove2.me/submissions/d5b99ec3-7fe3-4d6c-9bb4-c81c4a39792c

import Mathlib
import Definitions.hex_59.hex_a9.Def_WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs
import Theorems.hex_b3.hex_e4.Thm_WeilConjectures_Etale_isDiscreteValuationRing_adjoinRoot_X_pow_sub_C

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.flat_adjoinRoot_uniformizer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

/-- $B'$ is flat over $A_1$ -/
theorem _root_.solution {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [Algebra A B]
    (π : A) (hπ : Irreducible π) (πB : B) (hπB0 : πB ≠ 0) (e : ℕ) (he : 0 < e) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e) :
    let _ := isDomain_adjoinRoot_X_pow_sub_C π hπ e he
    let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Module.Flat (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) := by
  let _ := isDomain_adjoinRoot_X_pow_sub_C π hπ e he
  let _ := isLocalRing_adjoinRoot_X_pow_sub_C π hπ e he
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  obtain ⟨hdvr, hmax⟩ := isDiscreteValuationRing_adjoinRoot_X_pow_sub_C π hπ e he
  have hmono : (X ^ e - C (w : B) : B[X]).Monic := monic_X_pow_sub_C _ he.ne'
  have : Module.Free B (AdjoinRoot (X ^ e - C (w : B))) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' hmono).basis
  have hx : Irreducible (AdjoinRoot.root (X ^ e - C π)) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, hmax]
  have ht : IsUnit (AdjoinRoot.root (X ^ e - C (w : B))) := by
    have hr : AdjoinRoot.root (X ^ e - C (w : B)) ^ e = AdjoinRoot.of _ (w : B) := by
      have := AdjoinRoot.eval₂_root (X ^ e - C (w : B))
      simpa [sub_eq_zero] using this
    exact (isUnit_pow_iff he.ne').1 (hr ▸ w.isUnit.map _)
  have hφx : algebraMap (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B)))
      (AdjoinRoot.root _) = AdjoinRoot.of _ πB * AdjoinRoot.root _ := by
    show adjoinRootUniformizerMap π πB e w hw _ = _
    simp [adjoinRootUniformizerMap]
  have htf : Module.IsTorsionFree (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a b hab
    by_contra h
    push Not at h
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h.1 hx
    rw [hu, Algebra.smul_def, map_mul, map_pow, hφx, mul_pow] at hab
    have hb : (πB ^ n) • b = 0 := by
      have hunit : IsUnit (algebraMap (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B)))
          (u : AdjoinRoot (X ^ e - C π)) * AdjoinRoot.root (X ^ e - C (w : B)) ^ n) :=
        (u.isUnit.map _).mul (ht.pow n)
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_pow]
      have : (AdjoinRoot.of _ πB ^ n) * b * (algebraMap _ _ (u : AdjoinRoot (X ^ e - C π)) *
          AdjoinRoot.root (X ^ e - C (w : B)) ^ n) = 0 := by
        rw [← hab]; ring
      exact (hunit.mul_left_eq_zero).1 this
    exact h.2 ((smul_eq_zero.1 hb).resolve_left (pow_ne_zero n hπB0))
  infer_instance

end WeilConjectures.Etale

end
