-- Prove2me | solution 1 for GlobalTheory.UCls.Det.exists_isKM_of_unit_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:00.280298+00:00
-- url     : https://prove2.me/submissions/8f2f2ee7-66fe-4636-9518-eb200362707f

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Theorems.hex_29.hex_36.Thm_GlobalTheory_UCls_Det_hermA_add_left
import Theorems.hex_9a.hex_f9.Thm_GlobalTheory_UCls_Det_hermA_add_right
import Theorems.hex_31.hex_74.Thm_GlobalTheory_UCls_Det_mul_mem_adelicCompletionIntegral
import Theorems.hex_71.hex_8f.Thm_GlobalTheory_UCls_Det_galoisAut_mem_adelicCompletionIntegral
import Theorems.hex_e0.hex_7a.Thm_GlobalTheory_UCls_Det_smul_mem_hat
import Theorems.hex_47.hex_2b.Thm_GlobalTheory_UCls_Det_adelicHermitianFormGalois_mem_integral
import Theorems.hex_c8.hex_a9.Thm_GlobalTheory_AdLat_Model_hermA_smul_left
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_AdLat_Model_hermA_smul_right
import Theorems.hex_89.hex_56.Thm_GlobalTheory_AdLat_Model_hermA_symm
import Theorems.hex_4b.hex_98.Thm_GlobalTheory_AdLat_Scale_smul_mem_hat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UCls.Det
theorem _root_.solution (c : E ≃ₐ[F] E) (hc : ∀ x, c (c x) = x) (G : Matrix (Fin n) (Fin n) E)
    (hG : ∀ a b, c (G a b) = G b a) (Λ : Submodule (𝓞 E) (Fin n → E))
    (hL : ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ (∑ a, ∑ b, x a * G a b * c (y b))) (M : ℕ)
    {e : Fin n → RA F E} (he : e ∈ hat F (Λ : Set (Fin n → E))) {b : RA F E}
    (hb : b ∈ hat1 F {x : E | IsIntegral ℤ x}) (hbe : b * hermA c G e e = 1) {k y : RA F E} (hk : IsTA c k)
    (hy : y ∈ hat1 F {x : E | IsIntegral ℤ x}) (hky : k - 1 = M • y) :
    ∃ g, IsKM c G (Λ : Set (Fin n → E)) M g ∧ g.det = k := by
  unfold IsTA at hk
  let w : Fin n → RA F E := fun a => ∑ j, ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ G a j) * sg _ c (e j)
  have hw : ∀ x, w ⬝ᵥ x = hermA c G x e := by
    intro x
    simp only [w, dotProduct, hermA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  let g : Matrix (Fin n) (Fin n) (RA F E) := 1 + vecMulVec (((k - 1) * b) • e) w
  have hg : ∀ x, g *ᵥ x = x + ((k - 1) * b * hermA c G x e) • e := by
    intro x
    rw [← hw]
    funext i
    simp only [g, add_mulVec, one_mulVec, vecMulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have hdet : g.det = k := by
    simp only [g]
    rw [vecMulVec_eq (ι := Unit), det_one_add_replicateCol_mul_replicateRow, hw, Model.hermA_smul_left]
    linear_combination (k - 1) * hbe
  have hsb : sg _ c b = b := by
    have := congrArg (sg _ c) hbe
    rw [map_mul, map_one, Model.hermA_symm c hc G hG] at this
    linear_combination b * this - sg _ c b * hbe
  have hsk : sg _ c k - 1 = M • sg _ c y := by
    have := congrArg (sg _ c) hky
    rwa [map_sub, map_one, map_nsmul] at this
  refine ⟨g, ⟨⟨?_, fun x z => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩, hdet⟩
  · rw [hdet]
    exact IsUnit.of_mul_eq_one _ hk
  · rw [hg, hg]
    simp only [hermA_add_left, hermA_add_right, Model.hermA_smul_left, Model.hermA_smul_right, map_mul,
      map_sub, map_one, hsb, Model.hermA_symm c hc G hG]
    linear_combination (b * hermA c G x e * hermA c G e z) * hk
      + ((k - 1) * (sg _ c k - 1) * b * hermA c G x e * hermA c G e z) * hbe
  · refine ⟨(y * b * hermA c G x e) • e,
      smul_mem_hat Λ (mul_mem_adelicCompletionIntegral (mul_mem_adelicCompletionIntegral hy hb) (adelicHermitianFormGalois_mem_integral c G _ hL hx he)) he, ?_⟩
    rw [hg, hky, add_sub_cancel_left, smul_mul_assoc, smul_mul_assoc, smul_assoc]
  · refine ⟨x + ((sg _ c k - 1) * b * hermA c G x e) • e, add_mem hx (smul_mem_hat Λ (mul_mem_adelicCompletionIntegral
      (mul_mem_adelicCompletionIntegral ?_ hb) (adelicHermitianFormGalois_mem_integral c G _ hL hx he)) he), ?_⟩
    · rw [hsk]
      exact nsmul_mem (galoisAut_mem_adelicCompletionIntegral c hy) M
    · rw [hg, add_assoc, ← add_smul, hermA_add_left, Model.hermA_smul_left]
      have : (sg _ c k - 1) * b * hermA c G x e + (k - 1) * b *
          (hermA c G x e + (sg _ c k - 1) * b * hermA c G x e * hermA c G e e) = 0 := by
        linear_combination (b * hermA c G x e) * hk
          + ((k - 1) * (sg _ c k - 1) * b * hermA c G x e) * hbe
      rw [this, zero_smul, add_zero]
end GlobalTheory.UCls.Det
