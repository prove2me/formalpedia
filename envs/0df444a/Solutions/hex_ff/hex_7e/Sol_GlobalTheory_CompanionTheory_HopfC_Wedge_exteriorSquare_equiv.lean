-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Wedge.exteriorSquare_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:33:10.523115+00:00
-- url     : https://prove2.me/submissions/26377327-90f7-4dda-a2f2-bead5c9c0b7b

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
import Theorems.hex_2b.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_HopfC_Wedge_form__Multi_344f35d4e249
import Theorems.hex_d2.hex_cc.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_eq_zero_of_form
import Theorems.hex_3d.hex_5c.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_eq_zero_of_iter
import Theorems.hex_59.hex_a2.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_mem_of_iter
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
namespace GlobalTheory.CompanionTheory.HopfC.Wedge
theorem _root_.solution {R : Type} [CommRing R] (H : ℕ → Type) [∀ n, AddCommGroup (H n)]
    [∀ n, Module R (H n)] (g : ℕ) (b : Module.Basis (Fin g) R (H 1)) (one : H 0)
    (L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1))
    (D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n) (τ : ∀ n, H n →ₗ[R] H n)
    (hone : ∀ r : R, r • one = 0 → r = 0) (hL0 : ∀ x, L 0 x one = x)
    (hD0 : ∀ l x, D 0 l x = l x • one)
    (hD : ∀ n l x z, D (n + 1) l (L (n + 1) x z) = l x • τ (n + 1) z - L n x (D n l z))
    (hτ : ∀ n x z, τ (n + 2) (L (n + 1) x z) = L (n + 1) x (τ (n + 1) z))
    (hτ1 : ∀ x, τ 1 x = x) (hτ2 : ∀ y, τ 2 y = y) (hS : Subsingleton (H (g + 2))) :
    ∃ e : ⋀[R]^2 (H 1) ≃ₗ[R] H 2, ∀ a b, e (exteriorPower.ιMulti R 2 ![a, b]) = L 1 a b := by
  have hsub : ∀ n, n = g → ∀ w : H (n + 2), w = 0 := by
    rintro n rfl w
    exact @Subsingleton.elim _ hS w 0
  have hlen : (List.map b (List.finRange g)).length = g := by simp
  have hzero : ∀ w : H ((List.map b (List.finRange g)).length + 2), w = 0 := fun w => hsub _ hlen w
  have hD1 : ∀ (l : Module.Dual R (H 1)) (x y : H 1), D 1 l (L 1 x y) = l x • y - l y • x := by
    intro l x y
    have h : D 1 l (L 1 x y) = l x • τ 1 y - L 0 x (D 0 l y) := hD 0 l x y
    rw [hτ1, hD0, map_smul, hL0] at h
    exact h
  have hLxx : ∀ x : H 1, L 1 x x = 0 := by
    intro x
    refine GlobalTheory.CompanionTheory.HopfC.Wedge.eq_zero_of_iter hD hτ b (hτ2 _) ?_ (List.finRange g)
      (List.nodup_finRange g) (hzero _)
    intro l
    rw [hD1, sub_self]
  obtain ⟨φ, hφ⟩ : ∃ φ : ⋀[R]^2 (H 1) →ₗ[R] H 2,
      ∀ v : Fin 2 → H 1, φ (exteriorPower.ιMulti R 2 v) = L 1 (v 0) (v 1) :=
    ⟨exteriorPower.alternatingMapLinearEquiv (GlobalTheory.CompanionTheory.HopfC.Wedge.alt (N := H 2) (L 1) hLxx),
      fun v => exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v⟩
  have hext : ∀ l l' : Module.Dual R (H 1),
      (D 0 l').comp ((D 1 l).comp φ) = (GlobalTheory.CompanionTheory.HopfC.Wedge.form l l').smulRight one := by
    intro l l'
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
      GlobalTheory.CompanionTheory.HopfC.Wedge.form_ιMulti, hφ, hD1, hD0, map_sub, map_smul, smul_eq_mul]
    congr 1
    ring
  have key : ∀ (l l' : Module.Dual R (H 1)) (t : ⋀[R]^2 (H 1)),
      D 0 l' (D 1 l (φ t)) = GlobalTheory.CompanionTheory.HopfC.Wedge.form l l' t • one := fun l l' t =>
    LinearMap.congr_fun (hext l l') t
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    apply GlobalTheory.CompanionTheory.HopfC.Wedge.eq_zero_of_form b t
    intro l l'
    apply hone
    rw [← key l l' t, ht, map_zero, map_zero]
  have hsurj : Function.Surjective φ := by
    intro y
    have hy : y ∈ GlobalTheory.CompanionTheory.HopfC.Wedge.M L b Set.univ 1 :=
      GlobalTheory.CompanionTheory.HopfC.Wedge.mem_of_iter hD hτ b (hτ2 y) (List.finRange g)
        (List.nodup_finRange g) ∅ (by simp)
        (by rw [hzero (GlobalTheory.CompanionTheory.HopfC.Wedge.iter L y _)]; exact Submodule.zero_mem _)
    have hle : GlobalTheory.CompanionTheory.HopfC.Wedge.M L b Set.univ 1 ≤ LinearMap.range φ := by
      unfold GlobalTheory.CompanionTheory.HopfC.Wedge.M
      rw [Submodule.span_le]
      rintro w ⟨i, -, z, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_range]
      exact ⟨exteriorPower.ιMulti R 2 ![b i, z], by simpa using hφ ![b i, z]⟩
    exact LinearMap.mem_range.mp (hle hy)
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  refine ⟨LinearEquiv.ofBijective φ hbij, fun a a' => ?_⟩
  first
    | (rw [LinearEquiv.ofBijective_apply]; simpa using hφ ![a, a'])
    | exact hφ ![a, a']
    | simpa using hφ ![a, a']
end GlobalTheory.CompanionTheory.HopfC.Wedge
