-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Jacobian.exists_jacobian_minor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:19.465389+00:00
-- url     : https://prove2.me/submissions/c4a2792c-23c6-430e-81a6-933a18cb3bbd

import Mathlib
import Definitions.hex_c2.hex_f9.Def_WeilConjectures_ArtinApprox_JacobianFormallySmooth
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Jacobian.exists_jacobian_minor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Jacobian

open IsLocalRing MvPolynomial

universe u v

section Main

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

/-- Jacobian minor at a prime with formally smooth residue field -/
theorem _root_.solution (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    [Algebra.FormallySmooth K (ResidueField (Localization.AtPrime I))] :
    ∃ (h : ℕ) (f : Fin h → MvPolynomial σ K) (e : Fin h → σ),
      (∀ i, f i ∈ I) ∧ Function.Injective e ∧
      h = Module.finrank (ResidueField (Localization.AtPrime I))
        (CotangentSpace (Localization.AtPrime I)) ∧
      (Ideal.span (Set.range f)).map (algebraMap _ (Localization.AtPrime I)) =
        I.map (algebraMap _ (Localization.AtPrime I)) ∧
      (Matrix.of fun i j ↦ pderiv (e j) (f i)).det ∉ I ∧
      ∃ q ∉ I, ∀ g ∈ I, q * g ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨κ, a, -, hsp, hli⟩ :=
    exists_linearIndependent' (ResidueField (Localization.AtPrime I)) (cotangentOfMem I)
  rw [span_range_cotangentOfMem] at hsp
  have : Finite κ := hli.finite_of_isNoetherian
  let eκ := Finite.equivFin κ
  let g : Fin (Nat.card κ) → I := fun i ↦ a (eκ.symm i)
  have hli' : LinearIndependent (ResidueField (Localization.AtPrime I))
      (fun i ↦ cotangentOfMem I (g i)) :=
    hli.comp _ eκ.symm.injective
  have hsp' : Submodule.span (ResidueField (Localization.AtPrime I))
      (Set.range fun i ↦ cotangentOfMem I (g i)) = ⊤ := by
    rw [← hsp]
    congr 1
    exact eκ.symm.surjective.range_comp (cotangentOfMem I ∘ a)
  have hgen := map_span_eq_of_span_cotangentOfMem I g hsp'
  have hM := linearIndependent_residue_pderiv I g hli'
  obtain ⟨e, he, hdet⟩ := LinearIndependent.exists_det_submatrix_ne_zero _ hM
  obtain ⟨q, hq, hqI⟩ := exists_not_mem_mul_mem_of_map_le I _ hgen.ge
  refine ⟨Nat.card κ, fun i ↦ (g i : MvPolynomial σ K), e, fun i ↦ (g i).2, he, ?_, hgen, ?_,
    q, hq, hqI⟩
  · rw [Module.finrank_eq_card_basis (Module.Basis.mk hli' hsp'.ge), Fintype.card_fin]
  · intro hI
    rw [← residue_algebraMap_eq_zero_iff] at hI
    apply hdet
    rw [← Matrix.det_transpose]
    convert hI using 1
    rw [← RingHom.comp_apply, RingHom.map_det]
    congr 1

end Main

end WeilConjectures.ArtinApprox.Jacobian
end

end
