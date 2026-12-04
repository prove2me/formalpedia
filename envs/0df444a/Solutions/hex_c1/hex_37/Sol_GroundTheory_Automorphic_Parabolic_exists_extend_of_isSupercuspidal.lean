-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_extend_of_isSupercuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:53.518704+00:00
-- url     : https://prove2.me/submissions/17f28016-88eb-4e56-8ac0-abfe1c605755

import Mathlib
import Definitions.hex_bd.hex_39.Def_GroundTheory_AutomorphicForms_CuspidalSplittingPositivity
import Definitions.hex_2c.hex_58.Def_GroundTheory_AutomorphicForms_CuspidalSplittingProjective
import Theorems.hex_f8.hex_94.Thm_GroundTheory_Automorphic_Parabolic_exists_coeffSum_eq_smul_ne_zero
import Theorems.hex_eb.hex_94.Thm_GroundTheory_Automorphic_Parabolic_pairingMap_apply_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_08.hex_3e.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_inv_mul
import Theorems.hex_16.hex_04.Thm_GroundTheory_Automorphic_Parabolic_isAdmissible_of_isIrreducible
import Theorems.hex_f9.hex_4f.Thm_GroundTheory_Automorphic_Parabolic_quotSum_congr
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_c4.hex_68.Thm_GroundTheory_Automorphic_eq_of_invariant_of_eqOn
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_b3.hex_fa.Thm_GroundTheory_Automorphic_fixedProj_apply_act
import Theorems.hex_e0.hex_22.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_71.hex_2b.Thm_GroundTheory_Automorphic_toDoubleContragredient_bijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V U W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GL (Fin n) F) V}
  {ρ : Representation ℂ (GL (Fin n) F) U} {σ : Representation ℂ (GL (Fin n) F) W}
  {ω : GL (Fin n) F → ℂ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution [π.IsIrreducible] (hπ : IsSmooth π)
    (hsc : IsSupercuspidal π) (hωπ : HasCentralChar π ω) (hρ : IsSmooth ρ) (hσ : IsSmooth σ)
    (hωσ : HasCentralChar σ ω) (i : Representation.IntertwiningMap ρ σ) (hi : Injective i)
    (φ : Representation.IntertwiningMap ρ π) :
    ∃ Φ : Representation.IntertwiningMap σ π, Φ.comp i = φ := by
  obtain ⟨K, hKc, hKo, f, hf, v, hv, c, hc0, hc⟩ := exists_coeffSum_eq_smul_ne_zero hπ hsc hωπ
  obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have hω : ∀ z ∈ Subgroup.center (GL (Fin n) F), ω z⁻¹ * ω z = 1 :=
    fun z hz => hωπ.inv_mul hu₀ hz

  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective i.toLinearMap
    (LinearMap.ker_eq_bot.2 hi)
  let ψ : Module.Dual ℂ W := (f ∘ₗ φ.toLinearMap ∘ₗ l) ∘ₗ (fixedVectors σ K).subtype ∘ₗ
    fixedProj σ hσ hKc hKo
  have hψ : ∀ k ∈ K, ∀ x, ψ (σ k x) = ψ x := fun k hk x => by
    simp only [ψ, LinearMap.comp_apply, fixedProj_apply_act hσ hKc hKo hk]
  have hψi : ∀ u, ψ (i u) = f (φ u) := by
    have h := eq_of_invariant_of_eqOn hρ hKc hKo (f := ψ ∘ₗ i.toLinearMap)
      (g := f ∘ₗ φ.toLinearMap)
      (fun k hk u => by
        simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
          Representation.IntertwiningMap.isIntertwining, hψ k hk])
      (fun k hk u => by
        simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
          Representation.IntertwiningMap.isIntertwining, hf k hk])
      (fun u hu => by
        have hiu : i u ∈ fixedVectors σ K := map_mem_fixedVectors ρ i hu
        have hl' : l (i u) = u := LinearMap.congr_fun hl u
        simp only [ψ, LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
          Submodule.subtype_apply, fixedProj_apply_of_mem hσ hKc hKo hiu, hl'])
    exact fun u => LinearMap.congr_fun h u

  have hπa := isAdmissible_of_isIrreducible hπ
  let e := (toDoubleContragredient hπa.1).ofBijective (toDoubleContragredient_bijective hπa)
  let Φ₀ := pairingMap hπ hsc hωπ hωσ hω hKo hψ hv hσ
  refine ⟨c⁻¹ • (e.symm.toIntertwiningMap.comp Φ₀), ?_⟩
  have key : ∀ u, Φ₀ (i u) = c • toDoubleContragredient hπa.1 (φ u) := fun u =>
    Subtype.ext (LinearMap.ext fun ũ => by
      rw [pairingMap_apply_apply]
      change pairingSum π σ K ψ v (i u) ũ = c * (ũ : Module.Dual ℂ V) (φ u)
      unfold pairingSum
      calc quotSum (centerSup K) (fun g => ψ (σ g⁻¹ (i u)) * (ũ : Module.Dual ℂ V) (π g v))
          = quotSum (centerSup K) (fun g => (ũ : Module.Dual ℂ V) (f (π g⁻¹ (φ u)) • π g v)) :=
            quotSum_congr fun g => by
              rw [← Representation.IntertwiningMap.isIntertwining, hψi,
                Representation.IntertwiningMap.isIntertwining, map_smul, smul_eq_mul]
        _ = (ũ : Module.Dual ℂ V) (coeffSum π π K f v (φ u)) :=
            (linearMap_finsum _ (finite_support_coeffSum hπ hsc hKo hf (φ u))).symm
        _ = c * (ũ : Module.Dual ℂ V) (φ u) := by rw [hc, map_smul, smul_eq_mul])
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun u => ?_)
  change c⁻¹ • e.symm (Φ₀ (i u)) = φ u
  rw [key, map_smul]
  change c⁻¹ • c • e.symm (e (φ u)) = φ u
  rw [Representation.Equiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hc0, one_smul]
end GroundTheory.Automorphic.Parabolic
