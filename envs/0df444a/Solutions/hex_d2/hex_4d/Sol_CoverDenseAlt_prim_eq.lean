-- Prove2me | solution 1 for CoverDenseAlt.prim_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:03:41.082448+00:00
-- url     : https://prove2.me/submissions/027953af-ffa6-4d59-8ed2-0eb1d4ca8d6f

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_62.hex_55.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SquareZeroDeformationAdditivity
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_b2.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_KillsOverOfSquareZeroIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open TensorProduct
open CoverDenseAlt
namespace CoverDenseAlt
theorem _root_.solution {B M : Type} [CommRing B] [AddCommGroup M] (d : AddMonoidAlgebra B M) (e : B)
    (h : (Bialgebra.comulAlgHom B (AddMonoidAlgebra B M)) d +
      algebraMap B (AddMonoidAlgebra B M ⊗[B] AddMonoidAlgebra B M) e =
      (Algebra.TensorProduct.includeLeft : _ →ₐ[B] AddMonoidAlgebra B M ⊗[B] AddMonoidAlgebra B M) d +
      (Algebra.TensorProduct.includeRight : _ →ₐ[B] AddMonoidAlgebra B M ⊗[B] AddMonoidAlgebra B M) d) :
    d = algebraMap B _ e := by
  classical
  let c : M → (AddMonoidAlgebra B M →ₗ[B] B) := fun m =>
    (Finsupp.lapply m).comp (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap
  let ψ : M → (AddMonoidAlgebra B M ⊗[B] AddMonoidAlgebra B M →ₗ[B] B) := fun m =>
    TensorProduct.lift ((LinearMap.mul B B).compl₁₂ (c m) (c m))
  have hψ : ∀ m (x y : AddMonoidAlgebra B M), ψ m (x ⊗ₜ y) = x.coeff m * y.coeff m := fun _ _ _ => rfl
  have hΔ : ∀ m (x : AddMonoidAlgebra B M),
      ψ m (Bialgebra.comulAlgHom B (AddMonoidAlgebra B M) x) = x.coeff m := by
    intro m x
    rw [Bialgebra.comulAlgHom_apply]
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    | single a r =>
      rw [AddMonoidAlgebra.comul_single]
      simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, hψ,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
  have h1 : ∀ m, (1 : AddMonoidAlgebra B M).coeff m = if m = 0 then 1 else 0 := by
    intro m
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with p q q
    · rfl
    · exact absurd p.symm q
    · exact absurd q.symm p
    · rfl
  have hk : ∀ m, d.coeff m + e * ((1 : AddMonoidAlgebra B M).coeff m * (1 : AddMonoidAlgebra B M).coeff m) =
      d.coeff m * (1 : AddMonoidAlgebra B M).coeff m + (1 : AddMonoidAlgebra B M).coeff m * d.coeff m := by
    intro m
    have := congrArg (ψ m) h
    rw [map_add, map_add, hΔ, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, hψ, hψ, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.TensorProduct.one_def, hψ, smul_eq_mul] at this
    exact this
  have ha : ∀ m, (algebraMap B (AddMonoidAlgebra B M) e).coeff m = e * (1 : AddMonoidAlgebra B M).coeff m := by
    intro m
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hc : d.coeff = (algebraMap B (AddMonoidAlgebra B M) e).coeff := by
    ext m
    have := hk m
    rw [ha, h1] at *
    split_ifs at this ⊢ <;> simp at this ⊢ <;> first | linear_combination this | linear_combination -this
  rw [← AddMonoidAlgebra.ofCoeff_coeff d, hc, AddMonoidAlgebra.ofCoeff_coeff]
end CoverDenseAlt
