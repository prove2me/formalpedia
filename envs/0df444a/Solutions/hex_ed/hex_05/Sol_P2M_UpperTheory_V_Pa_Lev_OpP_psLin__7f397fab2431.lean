-- Prove2me | solution 1 for P2M_UpperTheory_V_Pa_Lev_OpP_psLin__7f397fab2431
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:09.02+00:00
-- url     : https://prove2.me/submissions/4bf531b8-0c4d-4600-8839-9a5e99691e41

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_c8.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_PsModule
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_PsLinSmall
import Definitions.hex_81.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_SpLocIdem
import Definitions.hex_ba.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_FreeSummand
import Definitions.hex_d7.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilMapMem
import Definitions.hex_6b.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_ChiApi
import Definitions.hex_2a.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_PairMap
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_8e.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_OpParts
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_5b.hex_7d.Thm_UpperTheory_V_Pa_Lev_psLin
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Pa.Lev.OpP
private theorem topNil_toModuleEnd_X_eq_top_of_pow_smul_mem {Λ τ R T Y : Type} [CommRing Λ] [CommRing R] [CommRing T] [Algebra Λ T]
    [AddCommGroup Y] [Module T Y] [Module Λ Y] [IsScalarTower Λ T Y] (I : Ideal Λ)
    (θ0 : MvPowerSeries τ R →+* T)
    (hn : ∀ s (k : ℕ) (x : Y), ∃ d : ℕ, θ0 (MvPowerSeries.X s) ^ d • x ∈ (I ^ k • ⊤ : Submodule Λ Y)) :
    topNil I (fun i => ((Module.toModuleEnd Λ (S := T) Y).comp θ0) (MvPowerSeries.X i)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  show ∀ (i : τ) (j : ℕ), ∀ᶠ (r : ℕ) in Filter.atTop, _
  intro i j
  obtain ⟨d, hd⟩ := hn i j x
  rw [Filter.eventually_atTop]
  refine ⟨d, fun r hr => ?_⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hr
  have key : (((Module.toModuleEnd Λ (S := T) Y).comp θ0) (MvPowerSeries.X i) ^ (d + e)) x
      = θ0 (MvPowerSeries.X i) ^ e • (θ0 (MvPowerSeries.X i) ^ d • x) := by
    rw [← map_pow, smul_smul, ← pow_add, Nat.add_comm e d, RingHom.comp_apply, map_pow θ0]
    rfl
  rw [key]
  let g : Y →ₗ[Λ] Y := Module.toModuleEnd Λ (S := T) Y (θ0 (MvPowerSeries.X i) ^ e)
  have hle : (I ^ j • ⊤ : Submodule Λ Y).map g ≤ I ^ j • ⊤ := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact hle ⟨_, hd, rfl⟩
end UpperTheory.V.Pa.Lev.OpP
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.Lev UpperTheory.V.Pa.Lev.OpP
namespace UpperTheory.V.Pa.Lev.OpP
theorem _root_.solution {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    {R τ S S' X X' : Type} [CommRing R] [Algebra Λ R] [Fintype τ] [CommRing S] [Algebra Λ S] [CommRing S'] [Algebra Λ S']
    [AddCommGroup X] [Module S X] [Module Λ X] [IsScalarTower Λ S X] [Module.Finite Λ X]
    [AddCommGroup X'] [Module S' X'] [Module Λ X'] [IsScalarTower Λ S' X'] [Module.Finite Λ X']
    (θ : MvPowerSeries τ R →+* S) (θ' : MvPowerSeries τ R →+* S')
    (h : ∀ c, θ (MvPowerSeries.C (algebraMap Λ R c)) = algebraMap Λ S c)
    (h' : ∀ c, θ' (MvPowerSeries.C (algebraMap Λ R c)) = algebraMap Λ S' c)
    (hn : ∀ s (k : ℕ) (x : X), ∃ d : ℕ, θ (MvPowerSeries.X s) ^ d • x ∈ (maximalIdeal Λ ^ k • ⊤ : Submodule Λ X))
    (hn' : ∀ s (k : ℕ) (x : X'), ∃ d : ℕ, θ' (MvPowerSeries.X s) ^ d • x ∈ (maximalIdeal Λ ^ k • ⊤ : Submodule Λ X'))
    (f : X →+ X') (hC : ∀ a x, f (θ (MvPowerSeries.C a) • x) = θ' (MvPowerSeries.C a) • f x)
    (hX : ∀ s x, f (θ (MvPowerSeries.X s) • x) = θ' (MvPowerSeries.X s) • f x) (t : MvPowerSeries τ R) (x : X) :
    f (θ t • x) = θ' t • f x := by
  have hΛ : ∀ (c : Λ) (x : X), f (c • x) = c • f x := by
    intro c x
    have hc := hC (algebraMap Λ R c) x
    rw [h, h', algebraMap_smul, algebraMap_smul] at hc
    exact hc
  let φ : X →ₗ[Λ] X' := { toFun := f, map_add' := f.map_add, map_smul' := hΛ }
  exact psLin Λ R X X' τ ((Module.toModuleEnd Λ (S := S) X).comp θ)
    ((Module.toModuleEnd Λ (S := S') X').comp θ') φ (topNil_toModuleEnd_X_eq_top_of_pow_smul_mem _ θ hn) (topNil_toModuleEnd_X_eq_top_of_pow_smul_mem _ θ' hn')
    (fun a m => hC a m) (fun i m => hX i m) t x
end UpperTheory.V.Pa.Lev.OpP
