-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_FibreRestrKer_proof_14a3013cd047
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:37.712664+00:00
-- url     : https://prove2.me/submissions/84d0ab09-3a0d-487f-8fe3-bd85da1d49fa

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_a9.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsFibreRestrKer
import Definitions.hex_31.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFibreSectionsFlat
import Definitions.hex_3a.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestrQuotTorsionFree
import Definitions.hex_5f.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFibreRestrKer
import Theorems.hex_7d.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_secs_iff_forall_sub_69edc3c1eb74
import Theorems.hex_bb.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_algebraMap_mul_mem_chart_0ccedebfb8fa
import Theorems.hex_1b.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_twist_idealSys_of_algebraMap_mul_mem_7c334198a913
import Theorems.hex_7e.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_mul_sub_mem_of_mem_twist_fibre_1e33c631d6b1
import Theorems.hex_46.hex_09.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_secs_sup_smul_le_secs_fibre_971306d43c47
import Theorems.hex_81.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_homogeneousComponent_map_eq_c75b8e5ef470
import Theorems.hex_20.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_homogeneousComponent_mem_primeOf_077b7ab281b2
import Theorems.hex_f9.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_of_map_mem_map_31a912463f73
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
open scoped Pointwise nonZeroDivisors
noncomputable section
universe u w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace FibreRestrKer
theorem _root_.solution (hS : SurjectiveClosed.Statement.{u, w}) : FibreRestrKer.Statement.{u, w} := by
  intro S _ _ F _ _ _ Ω _ _ _ _ N x L 𝔪 h𝔪 qq hq hconst e hsub

  have hhom : ∀ p ∈ qq, ∀ d : ℕ, homogeneousComponent d p ∈ qq := fun p hp d => by
    refine mem_of_map_mem_map (F := F) hq hconst ?_
    rw [← homogeneousComponent_map_eq]
    exact hsub.homog _ (Ideal.mem_map_of_mem _ hp) d
  have hle : primeOf (S := S) x ≤ qq := fun p hp => by
    rw [← sum_homogeneousComponent p]
    refine qq.sum_mem fun d _ => mem_of_map_mem_map (F := F) hq hconst (hsub.le ?_)
    have hd := homogeneousComponent_isHomogeneous d p
    rw [mem_primeOf_of_isHomogeneous x (hd.map _), aeval_map_algebraMap]
    exact (mem_primeOf_of_isHomogeneous x hd).mp (homogeneousComponent_mem_primeOf x hp d)

  by_cases h0 : 𝔪 = ⊥
  · subst h0
    refine Eventually.of_forall fun c => ?_
    rw [Ideal.map_bot, sup_bot_eq, Submodule.bot_smul, sup_bot_eq]
  obtain ⟨a₀, ha₀, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have := hq
  obtain ⟨c₀, hc₀⟩ := hS S Ω N x L qq hhom
  filter_upwards [eventually_ge_atTop c₀.toNat] with c hc
  have hcc : c₀ ≤ (c : ℤ) := by omega
  let Q : LineBundle S x := L.tensorProd (twistBundle S x (c : ℤ))
  have hQ : Q.toSubSystem = L.toSubSystem.twist (twistSys S x (c : ℤ)) := rfl
  rw [← hQ]
  refine le_antisymm (fun t ht => ?_) (secs_sup_smul_le_secs_fibre Q.toSubSystem qq 𝔪)

  have h𝔪0 : (𝔪 : FractionalIdeal S⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h0
  let K : Submodule S F := ((Q.toSubSystem.twist (idealSys x qq)).secs ⊔ 𝔪 • Q.toSubSystem.secs).comap
    ((LinearMap.toSpanSingleton F Ω t).restrictScalars S)
  suffices hK : (((𝔪 : FractionalIdeal S⁰ F) * (𝔪 : FractionalIdeal S⁰ F)⁻¹ : FractionalIdeal S⁰ F) :
      Submodule S F) ≤ K by
    have h1 := hK (by rw [mul_inv_cancel₀ h𝔪0]; exact FractionalIdeal.one_mem_one _)
    simpa [K] using h1
  rw [FractionalIdeal.coe_mul]
  refine Submodule.mul_le.mpr fun a ha b hb => ?_
  obtain ⟨a', ha', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
  have hb' : ∀ a ∈ 𝔪, ∃ d : S, b * algebraMap S F a = algebraMap S F d := by
    intro a ha
    obtain ⟨d, hd⟩ := (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff h𝔪0).mp hb _
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨a, ha, rfl⟩))
    exact ⟨d, hd.symm⟩
  have hbΩ : ∀ a ∈ 𝔪, ∃ d : S, algebraMap S Ω a * algebraMap F Ω b = algebraMap S Ω d := by
    intro a ha
    obtain ⟨d, hd⟩ := hb' a ha
    refine ⟨d, ?_⟩
    rw [IsScalarTower.algebraMap_apply S F Ω a, IsScalarTower.algebraMap_apply S F Ω d, ← hd, map_mul,
      mul_comm]

  have hdec : ∀ I, ∃ u ∈ (Q.twist (idealSys x qq)).sub I, algebraMap F Ω b * (t - u) ∈ Q.sub I :=
    fun I => exists_mul_sub_mem_of_mem_twist_fibre (F := F) Q.toSubSystem hhom 𝔪 hb' I
      (mem_secs_iff_forall_sub.mp ht I)
  choose u hu hbu using hdec

  obtain ⟨d₀, hd₀⟩ := hbΩ a₀ ha₀
  have hcompat : ∀ I₁ I₂ : Chart x, I₁.1 ⊆ I₂.1 →
      algebraMap F Ω b * (t - u I₁) - algebraMap F Ω b * (t - u I₂) ∈
        ((L.twist (twistSys S x (c : ℤ))).twist (idealSys x qq)).sub I₂ := by
    intro I₁ I₂ h
    refine mem_twist_idealSys_of_algebraMap_mul_mem hle hconst Q I₂ ha₀0
      (Submodule.sub_mem _ (Q.mono I₁ I₂ h _ (hbu I₁)) (hbu I₂)) ?_
    rw [show algebraMap S Ω a₀ * (algebraMap F Ω b * (t - u I₁) - algebraMap F Ω b * (t - u I₂)) =
      algebraMap S Ω d₀ * (u I₂ - u I₁) by rw [← hd₀]; ring]
    exact algebraMap_mul_mem_chart _ d₀ (Submodule.sub_mem _ (hu I₂)
      ((Q.toSubSystem.twist (idealSys x qq)).mono I₁ I₂ h _ (hu I₁)))
  obtain ⟨τ, hτ, hτs⟩ := hc₀ c hcc (fun I => algebraMap F Ω b * (t - u I)) (fun I => hbu I) hcompat

  obtain ⟨d', hd'⟩ := hbΩ a' ha'
  change (algebraMap S F a' * b) • t ∈ (Q.toSubSystem.twist (idealSys x qq)).secs ⊔ 𝔪 • Q.toSubSystem.secs
  have hsplit : (algebraMap S F a' * b) • t =
      (algebraMap S Ω a' * (algebraMap F Ω b * t) - a' • τ) + a' • τ := by
    rw [sub_add_cancel, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply S F Ω a', mul_assoc]
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (Submodule.smul_mem_smul ha' hτ))
  rw [mem_secs_iff_forall_sub]
  intro I
  rw [show algebraMap S Ω a' * (algebraMap F Ω b * t) - a' • τ = algebraMap S Ω d' * u I -
      algebraMap S Ω a' * (τ - algebraMap F Ω b * (t - u I)) by rw [Algebra.smul_def, ← hd']; ring]
  exact Submodule.sub_mem _ (algebraMap_mul_mem_chart _ d' (hu I)) (algebraMap_mul_mem_chart _ a' (hτs I))
end FibreRestrKer
end GroundTheory.Heights₂.Heights.Kleiman
