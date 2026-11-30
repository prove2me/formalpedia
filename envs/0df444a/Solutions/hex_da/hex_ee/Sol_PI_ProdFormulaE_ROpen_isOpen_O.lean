-- Prove2me | solution 1 for PI.ProdFormulaE.ROpen.isOpen_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:10:38.582313+00:00
-- url     : https://prove2.me/submissions/a9a4a041-7d46-43da-b531-c2bc4e4a8985

import Mathlib
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
import Definitions.hex_62.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_IsOpenAddSubgroup
import Theorems.hex_bf.hex_2e.Thm_PI_ProdFormulaE_ROpen_isOpen_addSubgroup
import Theorems.hex_fb.hex_4a.Thm_PI_ProdFormulaE_ROpen_isOpen_integer
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.ProdFormulaE PI.ProdFormulaE.ROpen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.ProdFormulaE.ROpen
theorem _root_.solution (L : Formalism.MainNotions.S.Loc.LocE F E) : IsOpen (L.O : Set E) := by
  classical
  haveI := L.top
  haveI := L.free
  haveI : Module.Finite F E := Module.finite_of_finrank_pos (by rw [L.rank]; norm_num)
  haveI : ContinuousAdd E := by
    first
      | exact IsModuleTopology.toContinuousAdd F E
      | exact inferInstance
      | (rw [IsModuleTopology.eq_moduleTopology F E]; exact ModuleTopology.continuousAdd F E)
  set b := Module.finBasis F E
  have hint : ∀ i, ∃ d : 𝒪[F], d ≠ 0 ∧ IsIntegral 𝒪[F] (algebraMap 𝒪[F] E d * b i) := by
    intro i
    have halg : IsAlgebraic 𝒪[F] (b i) :=
      (IsFractionRing.isAlgebraic_iff 𝒪[F] F E).2 (Algebra.IsIntegral.isIntegral (b i)).isAlgebraic
    obtain ⟨d, hd, hdi⟩ := halg.exists_integral_multiple
    exact ⟨d, hd, by simpa [Algebra.smul_def] using hdi⟩
  choose d hd0 hdi using hint
  set D : 𝒪[F] := ∏ i, d i with hD
  have hDint : ∀ i, IsIntegral 𝒪[F] (algebraMap 𝒪[F] E D * b i) := by
    intro i
    rw [hD, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc]
    exact (isIntegral_algebraMap).mul (hdi i)
  let f : E →ₗ[F] (Fin (Module.finrank F E) → F) := b.equivFun.toLinearMap
  have hf : Continuous f := IsModuleTopology.continuous_of_linearMap f
  let U : Set E := f ⁻¹' Set.pi Set.univ (fun _ => (fun c : F => c * ((D : 𝒪[F]) : F)⁻¹) ⁻¹' (𝒪[F] : Set F))
  have hcont : Continuous (fun c : F => c * ((D : 𝒪[F]) : F)⁻¹) := continuous_id.mul continuous_const
  have hUo : IsOpen U := hf.isOpen_preimage _
    (isOpen_set_pi Set.finite_univ fun _ _ => hcont.isOpen_preimage _ isOpen_integer)
  refine isOpen_addSubgroup L.O.toAddSubgroup U hUo ?_ ?_
  · intro i _
    simp [U, f]
  · intro x hx
    have hx' : ∀ i, b.repr x i * ((D : 𝒪[F]) : F)⁻¹ ∈ 𝒪[F] := fun i => hx i (Set.mem_univ i)
    show x ∈ L.O
    rw [← b.sum_repr x]
    refine Subring.sum_mem _ fun i _ => ?_
    have hD0 : ((D : 𝒪[F]) : F) ≠ 0 := by
      rw [hD]
      push_cast
      exact Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast hd0 j
    have e : b.repr x i • b i = algebraMap 𝒪[F] E ⟨_, hx' i⟩ * (algebraMap 𝒪[F] E D * b i) := by
      rw [← mul_assoc, ← map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply 𝒪[F] F E]
      congr 2
      show b.repr x i = b.repr x i * ((D : 𝒪[F]) : F)⁻¹ * ((D : 𝒪[F]) : F)
      rw [mul_assoc, inv_mul_cancel₀ hD0, mul_one]
    rw [e]
    exact L.O.mul_mem ((L.O_def _).2 isIntegral_algebraMap) ((L.O_def _).2 (hDint i))
end PI.ProdFormulaE.ROpen
