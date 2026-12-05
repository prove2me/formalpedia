-- Prove2me | solution 1 for WeilConjectures.Etale.exists_stage_lift_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:14.382437+00:00
-- url     : https://prove2.me/submissions/29213e4e-68dc-4a10-961f-1bd9915acbe7

import Mathlib
import Theorems.hex_5e.hex_8a.Thm_WeilConjectures_Etale_ProLim_mu_eq_zero
import Theorems.hex_60.hex_4a.Thm_WeilConjectures_Etale_ProLim_mu_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_stage_lift_of_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

section Mu

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

lemma res_comp (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) {j'' j' j : I}
    (b : j'' ⟶ j') (a : j' ⟶ j) x : res E q G (b ≫ a) x = res E q G b (res E q G a x) := by
  rw [res_apply, res_apply, res_apply, Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp,
    ← Functor.map_comp]

end Mu

end WeilConjectures.Etale.ProLim
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry WeilConjectures.Etale WeilConjectures.Etale.ProLim

universe u

namespace WeilConjectures.Etale

private lemma lift_of_cofiltered {I : Type*} [Category I] [IsCofiltered I]
    (M : I → Type*) [∀ j, AddCommGroup (M j)] {T : Type*} [AddCommGroup T]
    (res : ∀ {j' j : I}, (j' ⟶ j) → (M j →+ M j')) (μ : ∀ j, M j →+ T)
    (hμ : ∀ {j' j : I} (a : j' ⟶ j) (x : M j), μ j' (res a x) = μ j x)
    (hcomp : ∀ {j'' j' j : I} (b : j'' ⟶ j') (a : j' ⟶ j) (x : M j),
      res (b ≫ a) x = res b (res a x))
    (hsurj : ∀ z : T, ∃ (j : I) (x : M j), μ j x = z)
    (hker : ∀ (j : I) (x : M j), μ j x = 0 → ∃ (j' : I) (b : j' ⟶ j), res b x = 0)
    (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] (φ : A →+ T) :
    ∃ (j : I) (ψ : A →+ M j), (μ j).comp ψ = φ := by
  classical
  have : Module.FinitePresentation ℤ A := Module.finitePresentation_of_finite ℤ A
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' ℤ A

  choose J x hx using fun k : Fin n ↦ hsurj (φ (f (Pi.single k 1)))
  let O : Finset I := Finset.univ.image J
  have hJ : ∀ k, J k ∈ O := fun k ↦ Finset.mem_image_of_mem J (Finset.mem_univ k)
  let J0 : I := IsCofiltered.inf O ∅
  let y : Fin n → M J0 := fun k ↦ res (IsCofiltered.infTo O ∅ (hJ k)) (x k)
  have hy : ∀ k, μ J0 (y k) = φ (f (Pi.single k 1)) := fun k ↦ (hμ _ _).trans (hx k)
  let Ψ : (Fin n → ℤ) →+ M J0 :=
    { toFun := fun v ↦ ∑ k, v k • y k
      map_zero' := by simp
      map_add' := fun v w ↦ by simp [add_smul, Finset.sum_add_distrib] }
  have hsum : ∀ {N : ℕ} (v : Fin N → ℤ), v = ∑ k, v k • Pi.single k (1 : ℤ) := by
    intro N v
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hΨ : ∀ v, μ J0 (Ψ v) = φ (f v) := by
    intro v
    change μ J0 (∑ k, v k • y k) = _
    conv_rhs => rw [hsum v]
    simp only [map_sum, map_zsmul, hy]

  have hrel : ∀ r : Fin m, μ J0 (Ψ (g (Pi.single r 1))) = 0 := fun r ↦ by
    rw [hΨ, hfg.apply_apply_eq_zero, map_zero]
  choose K b hb using fun r : Fin m ↦ hker J0 _ (hrel r)
  let O' : Finset I := insert J0 (Finset.univ.image K)
  have hK : ∀ r, K r ∈ O' := fun r ↦
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem K (Finset.mem_univ r))
  have h0 : J0 ∈ O' := Finset.mem_insert_self _ _
  let H' : Finset (Σ' (X Y : I) (_ : X ∈ O') (_ : Y ∈ O'), X ⟶ Y) :=
    Finset.univ.image fun r ↦ ⟨K r, J0, hK r, h0, b r⟩
  let J1 : I := IsCofiltered.inf O' H'
  let t : J1 ⟶ J0 := IsCofiltered.infTo O' H' h0
  have ht : ∀ r, res t (Ψ (g (Pi.single r 1))) = 0 := by
    intro r
    have hc : IsCofiltered.infTo O' H' (hK r) ≫ b r = t :=
      IsCofiltered.infTo_commutes O' H' (hK r) h0
        (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    rw [← hc, hcomp, hb r, map_zero]

  let Ψ1 : (Fin n → ℤ) →+ M J1 := (res t).comp Ψ
  have hg0 : ∀ w, Ψ1 (g w) = 0 := by
    intro w
    rw [hsum w, map_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [LinearMap.map_smul_of_tower, map_zsmul]
    change w r • res t (Ψ (g (Pi.single r 1))) = 0
    rw [ht r, smul_zero]
  let L : (Fin n → ℤ) →ₗ[ℤ] M J1 := Ψ1.toIntLinearMap
  have hker' : LinearMap.ker f ≤ LinearMap.ker L := by
    intro v hv
    obtain ⟨w, rfl⟩ := (hfg v).mp hv
    exact hg0 w
  let ψlin : A →ₗ[ℤ] M J1 :=
    (LinearMap.ker f).liftQ L hker' ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  refine ⟨J1, ψlin.toAddMonoidHom, ?_⟩
  ext a
  obtain ⟨v, rfl⟩ := hf a
  have hq : (f.quotKerEquivOfSurjective hf).symm (f v) = Submodule.Quotient.mk v := by
    apply (f.quotKerEquivOfSurjective hf).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  have hψ : ψlin (f v) = Ψ1 v := by
    change (LinearMap.ker f).liftQ L hker' ((f.quotKerEquivOfSurjective hf).symm (f v)) = _
    rw [hq]
    rfl
  change μ J1 (ψlin (f v)) = φ (f v)
  rw [hψ]
  change μ J1 (res t (Ψ v)) = _
  rw [hμ, hΨ]

/-- Classes in Ext on a limit come from a stage, for finitely generated sources -/
theorem _root_.solution {Y : Scheme.{u}} {I : Type u} [SmallCategory I]
    [IsCofiltered I] {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
    (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
    (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    (φ : A →+ Ext (freeSheaf (Scheme.smallEtaleTopology c.pt) (topEt c.pt)) ((pstar p).obj G) q) :
    ∃ (j : I) (ψ : A →+ Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j)) G q),
      (WeilConjectures.Etale.ProLim.mu p hp q G j).comp ψ = φ :=
  lift_of_cofiltered (fun j ↦ Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j)) G q)
    (fun a ↦ res E q G a) (WeilConjectures.Etale.ProLim.mu p hp q G) (fun a x ↦ mu_res p hp q G a x)
    (fun b a x ↦ res_comp q G b a x) (mu_surjective hc p hp q G)
    (fun j x hx ↦ mu_eq_zero hc p hp q G j x hx) A φ

end WeilConjectures.Etale
end

end
