-- Prove2me | solution 1 for GlobalTheory.RayFieldCompare.clauses_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:51:09.975135+00:00
-- url     : https://prove2.me/submissions/b7cdbca3-b5ac-4ab7-ac59-0e087c32f8d2

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Theorems.hex_96.hex_82.Thm_GlobalTheory_RayFieldCompare_ker_eq_of_submonoid
import Theorems.hex_46.hex_3c.Thm_GlobalTheory_RayFieldCompare_extend_primeElt
import Theorems.hex_19.hex_a4.Thm_GlobalTheory_RayFieldCompare_mem_of_primeElt
import Theorems.hex_d5.hex_c9.Thm_GlobalTheory_RayFieldCompare_closure_integral
import Theorems.hex_04.hex_02.Thm_GlobalTheory_RayFieldCompare_exists_integral
import Theorems.hex_d2.hex_c1.Thm_GlobalTheory_RayFieldCompare_mem_rayPrincipal_iff
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_RayFieldCompare_exists_isFrob
import Theorems.hex_35.hex_a3.Thm_GlobalTheory_RayFieldCompare_isFrob_unique
import Theorems.hex_40.hex_28.Thm_GlobalTheory_RayFieldCompare_forall_heckeIdeal_iff
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K] [NumberField K]
variable (L : Type) [Field L] [NumberField L] [Algebra K L]
namespace GlobalTheory.RayFieldCompare
theorem _root_.solution [IsAbelianGalois K L] (𝔪 : Ideal (𝓞 K)) :
    ((∀ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔪 → UnramIn L 𝔭) ∧
      Subgroup.closure {σ : L ≃ₐ[K] L | ∃ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔪 ∧ IsFrob L 𝔭 σ} = ⊤ ∧
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I 𝔪 →
        ((∀ χ : (L ≃ₐ[K] L) →* ℂˣ, heckeIdeal L χ I = 1) ↔
          ∃ α β : 𝓞 K, RayPair 𝔪 α β ∧ I * Ideal.span {β} = Ideal.span {α})) ↔
    ∃ Art : RayClassGroup 𝔪 ≃* (L ≃ₐ[K] L),
      ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (h : ¬ 𝔭.asIdeal ∣ 𝔪),
        UnramIn L 𝔭 ∧ IsFrob L 𝔭 (Art (primeClass 𝔪 𝔭 h)) := by
  constructor
  · rintro ⟨hu, hg, hk⟩
    letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := mul_comm' }
    choose fr hfr using exists_isFrob (K := K) L
    let ψ : idealsPrimeTo 𝔪 →* (L ≃ₐ[K] L) := extend 𝔪 fr
    have hψ : ∀ 𝔭 h, UnramIn L 𝔭 ∧ IsFrob L 𝔭 (ψ (primeElt 𝔪 𝔭 h)) := fun 𝔭 h =>
      ⟨hu 𝔭 h, by rw [extend_primeElt]; exact hfr 𝔭⟩
    have hker : ψ.ker = (rayPrincipal 𝔪).subgroupOf (idealsPrimeTo 𝔪) := by
      refine ker_eq_of_submonoid (integral 𝔪) (closure_integral 𝔪) _ ψ ?_
      rintro J ⟨I, hI, hc, hJ⟩
      rw [← forall_heckeIdeal_iff L 𝔪 ψ hψ I hI J hJ, hk I hI hc, mem_rayPrincipal_iff 𝔪 I J hJ]
    have hsurj : Function.Surjective ψ := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← hg, Subgroup.closure_le]
      rintro σ ⟨𝔭, h, hσ⟩
      exact ⟨primeElt 𝔪 𝔭 h, isFrob_unique L (hu 𝔭 h) (hψ 𝔭 h).2 hσ⟩
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj), hψ⟩
  · rintro ⟨Art, h⟩
    let ψ : idealsPrimeTo 𝔪 →* (L ≃ₐ[K] L) := Art.toMonoidHom.comp (QuotientGroup.mk' _)
    have hψ : ∀ 𝔭 h, UnramIn L 𝔭 ∧ IsFrob L 𝔭 (ψ (primeElt 𝔪 𝔭 h)) := h
    refine ⟨fun 𝔭 hp => (h 𝔭 hp).1, ?_, fun I hI hc => ?_⟩
    · have := mem_of_primeElt 𝔪 ((Subgroup.closure {σ : L ≃ₐ[K] L | ∃ 𝔭 : HeightOneSpectrum (𝓞 K),
        ¬ 𝔭.asIdeal ∣ 𝔪 ∧ IsFrob L 𝔭 σ}).comap ψ) fun 𝔭 hp => Subgroup.subset_closure ⟨𝔭, hp, (hψ 𝔭 hp).2⟩
      refine eq_top_iff.2 fun σ _ => ?_
      obtain ⟨c, rfl⟩ := Art.surjective σ
      obtain ⟨J, rfl⟩ := QuotientGroup.mk_surjective c
      exact (this ▸ Subgroup.mem_top J : J ∈ Subgroup.comap ψ _)
    · obtain ⟨J, hJ⟩ := exists_integral 𝔪 I hI hc
      rw [forall_heckeIdeal_iff L 𝔪 ψ hψ I hI J hJ, ← mem_rayPrincipal_iff 𝔪 I J hJ,
        ← QuotientGroup.eq_one_iff]
      exact Art.map_eq_one_iff
end GlobalTheory.RayFieldCompare
