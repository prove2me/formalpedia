-- Prove2me | solution 1 for P2M_LateralTheory_E_EmbedNonDeg__EmbedNonDeg_of_7d4f813c3fdf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:38:40.650049+00:00
-- url     : https://prove2.me/submissions/40b7635b-bb53-48f8-b4f9-66c074da5d22

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_2d.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDegOf
import Theorems.hex_be.hex_1d.Thm_P2M_LateralTheory_E_EmbedNonDeg__germ_res_0a4de1003598
import Theorems.hex_f7.hex_68.Thm_P2M_LateralTheory_E_EmbedNonDeg__rA_res_2cb4c6a4389f
import Theorems.hex_3f.hex_c4.Thm_P2M_LateralTheory_E_EmbedNonDeg__int_adjoin_a45c0e4f651a
import Theorems.hex_64.hex_b8.Thm_P2M_LateralTheory_E_EmbedNonDeg__int_A_f831866ff3b8
import Theorems.hex_26.hex_00.Thm_P2M_LateralTheory_E_EmbedNonDeg__range_loc_bd2755bdcc86

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
  LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.EmbedNonDeg₂
namespace LateralTheory.E.EmbedNonDeg₂
theorem _root_.solution : EmbedNonDeg := by
  intro A _ _ Z p hI hTop hN
  obtain ⟨U, V, s, s', hU, hV, hUV, hsU, hsV, ⟨z, hz⟩, hss, hiU, hiV⟩ := hN
  have hzU : z ∈ U := (inf_le_left : U ⊓ V ≤ U) hz
  have hzV : z ∈ V := (inf_le_right : U ⊓ V ≤ V) hz
  have : Nonempty U := ⟨⟨z, hzU⟩⟩
  have : Nonempty V := ⟨⟨z, hzV⟩⟩
  have : Nonempty (U ⊓ V : Z.Opens) := ⟨⟨z, hz⟩⟩
  have : Nonempty (U ⊔ V : Z.Opens) := ⟨⟨z, (le_sup_left : U ≤ U ⊔ V) hzU⟩⟩
  let φU : Γ(Z, U) →+* Z.functionField := (Z.germToFunctionField U).hom
  let φV : Γ(Z, V) →+* Z.functionField := (Z.germToFunctionField V).hom
  let φW : Γ(Z, U ⊓ V) →+* Z.functionField := (Z.germToFunctionField (U ⊓ V)).hom
  let φT : Γ(Z, U ⊔ V) →+* Z.functionField := (Z.germToFunctionField (U ⊔ V)).hom
  let _ : Algebra A Z.functionField := (φU.comp (rA p U)).toAlgebra
  have hcU : ∀ a, φU (rA p U a) = algebraMap A Z.functionField a := fun a => rfl
  have rL : ∀ x, φW (Z.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x) = φU x :=
    fun x => germ_res U (U ⊓ V) inf_le_left x
  have rR : ∀ x, φW (Z.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op x) = φV x :=
    fun x => germ_res V (U ⊓ V) inf_le_right x
  have hcV : ∀ a, φV (rA p V a) = algebraMap A Z.functionField a := by
    intro a
    rw [← hcU a, ← rL, ← rR, rA_res, rA_res]
  have hmul : φU s * φV s' = 1 := by
    have h := congrArg φW hss
    rw [map_mul, map_one, rL, rR] at h
    exact h
  have ht : φU s ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hs0' : φV s' ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  have hs'inv : φV s' = (φU s)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  let B : Subalgebra A Z.functionField :=
    { toSubsemiring := φU.rangeS, algebraMap_mem' := fun a => ⟨rA p U a, hcU a⟩ }
  let C : Subalgebra A Z.functionField :=
    { toSubsemiring := φV.rangeS, algebraMap_mem' := fun a => ⟨rA p V a, hcV a⟩ }
  have hWB : φW.range = (AdjoinInv B (φU s)).toSubring :=
    range_loc hU s hsU inf_le_left φU φW rL B (fun _ => Iff.rfl) ht ⟨_, (rR s').trans hs'inv⟩
  have hWC : φW.range = (AdjoinInv C (φV s')).toSubring :=
    range_loc hV s' hsV inf_le_right φV φW rR C (fun _ => Iff.rfl) hs0'
      ⟨_, (rL s).trans (by rw [hs'inv, inv_inv])⟩
  have hglue : AdjoinInv B (φU s) = Algebra.adjoin A ((C : Set Z.functionField) ∪ {φU s}) := by
    have h2 := Subalgebra.toSubring_injective (hWB.symm.trans hWC)
    rw [h2, AdjoinInv, hs'inv, inv_inv]
  have hTop' : (rA p (U ⊔ V)).IsIntegral := by rw [hUV]; exact hTop
  have hcT : ∀ a, φT (rA p (U ⊔ V) a) = algebraMap A Z.functionField a := by
    intro a
    rw [← hcU a, ← rA_res p (le_sup_left : U ≤ U ⊔ V) a]
    exact (germ_res (U ⊔ V) U le_sup_left _).symm
  have hBC : ∀ x ∈ B, x ∈ C → IsIntegral A x := by
    intro x hxB hxC
    obtain ⟨u, hu⟩ := hxB
    obtain ⟨v, hv⟩ := hxC
    have heq : Z.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op u =
        Z.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op v :=
      Z.germToFunctionField_injective (U ⊓ V) (((rL u).trans (hu.trans hv.symm)).trans (rR v).symm)
    let g := (Z.sheaf.objSupIsoProdEqLocus U V).inv ⟨(u, v), heq⟩
    have hg : Z.presheaf.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op g = u :=
      Z.sheaf.objSupIsoProdEqLocus_inv_fst U V _
    have hx : x = φT g := by
      rw [← hu, ← hg]; exact germ_res (U ⊔ V) U le_sup_left g
    rw [hx]
    exact int_A (rA p (U ⊔ V)) hTop' φT hcT g
  have intB : ∀ b ∈ B, IsIntegral (Algebra.adjoin A {φU s}) b := by
    intro b hb
    obtain ⟨x, rfl⟩ := hb
    exact int_adjoin (Polynomial.eval₂RingHom (rA p U) s) hiU φU (φU s)
      (fun a => by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; exact hcU a)
      (by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]) x
  have intC : ∀ c ∈ C, IsIntegral (Algebra.adjoin A {(φU s)⁻¹}) c := by
    intro c hc
    obtain ⟨x, rfl⟩ := hc
    exact int_adjoin (Polynomial.eval₂RingHom (rA p V) s') hiV φV (φU s)⁻¹
      (fun a => by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; exact hcV a)
      (by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; exact hs'inv) x
  refine ⟨Z.functionField, inferInstance, inferInstance, B, C, φU s,
    ⟨ht, ⟨s, rfl⟩, ⟨s', hs'inv⟩, intB, intC, hglue⟩, hBC, ?_⟩
  exact ⟨U, V, φU, φV, φW, hU, hV, hsU ▸ hU.basicOpen s, hUV,
    Z.germToFunctionField_injective U, Z.germToFunctionField_injective V,
    Z.germToFunctionField_injective (U ⊓ V), SetLike.ext fun _ => Iff.rfl, SetLike.ext fun _ => Iff.rfl, hWB,
    rL, rR, fun a => rfl, hcV⟩
end LateralTheory.E.EmbedNonDeg₂
