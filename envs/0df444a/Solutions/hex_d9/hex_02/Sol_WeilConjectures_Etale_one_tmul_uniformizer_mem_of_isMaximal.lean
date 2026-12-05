-- Prove2me | solution 1 for WeilConjectures.Etale.one_tmul_uniformizer_mem_of_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:15.565954+00:00
-- url     : https://prove2.me/submissions/a54695c4-959f-49e1-ac9c-8a42175e6940

import Mathlib
import Theorems.hex_af.hex_fc.Thm_WeilConjectures_Etale_isScalarTower_adjoinRootPowMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.one_tmul_uniformizer_mem_of_isMaximal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B]
  (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB}) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
  (hw : algebraMap A B π = w * πB ^ e)

include hπB he hd in

/-- $1\otimes\pi_B$ lies in every maximal ideal of $S$ -/
theorem _root_.solution
    (Q : Ideal (letI := (adjoinRootPowMap π e d).toAlgebra
      letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
      AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))))
    [Q.IsMaximal] :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    (1 : AdjoinRoot (X ^ (e * d) - C π)) ⊗ₜ[AdjoinRoot (X ^ e - C π)]
      AdjoinRoot.of (X ^ e - C (w : B)) πB ∈ Q := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  set A₁ := AdjoinRoot (X ^ e - C π)
  set O₁ := AdjoinRoot (X ^ (e * d) - C π)
  set B' := AdjoinRoot (X ^ e - C (w : B))
  have := isScalarTower_adjoinRootPowMap π e d
  have hO : Module.Finite A O₁ :=
    (monic_X_pow_sub_C π (Nat.mul_ne_zero he.ne' hd.ne')).finite_adjoinRoot
  have hO1 : Module.Finite A₁ O₁ := Module.Finite.of_restrictScalars_finite A A₁ O₁
  have hB' : Module.Finite B B' := (monic_X_pow_sub_C (w : B) he.ne').finite_adjoinRoot
  let c := (Algebra.TensorProduct.comm A₁ O₁ B').symm.toRingEquiv
  let Q' : Ideal (B' ⊗[A₁] O₁) := Q.comap (c : B' ⊗[A₁] O₁ →+* O₁ ⊗[A₁] B')
  have hQ' : Q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ c.surjective
  have h1 : (Q'.under B').IsMaximal := Ideal.IsMaximal.under B' Q'
  have h2 : ((Q'.under B').under B).IsMaximal := Ideal.IsMaximal.under B (Q'.under B')
  have h3 : (Q'.under B').under B = maximalIdeal B := IsLocalRing.eq_maximalIdeal h2
  have h4 : πB ∈ (Q'.under B').under B := by
    rw [h3, hπB]; exact Ideal.mem_span_singleton_self πB
  have h5 : (algebraMap B B' πB) ⊗ₜ[A₁] (1 : O₁) ∈ Q' := by
    simpa [Ideal.under, Algebra.TensorProduct.algebraMap_apply] using h4
  have h6 := Ideal.mem_comap.1 h5
  exact (by simpa [c] using h6 : (1 : O₁) ⊗ₜ[A₁] (algebraMap B B' πB) ∈ Q)

end WeilConjectures.Etale

end
