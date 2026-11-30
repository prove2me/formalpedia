-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_IntegralPointOfAlgebraicDomain_proof_1ffefdb0fcbb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:23:02.703214+00:00
-- url     : https://prove2.me/submissions/59e8baf7-0f42-4b36-be9f-5f95695bcc0c

import Mathlib
import Definitions.hex_cc.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsIntegralPointAlgebraic
import Definitions.hex_72.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_NormLeOneIffIsIntegralElemOfEquiv
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_f1.hex_80.Def_GroundTheory_GlobalFields_CompletionAtPlace
import Definitions.hex_68.hex_cd.Def_GroundTheory_GlobalFields_CompletionAtPlace_Integers
import Definitions.hex_69.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PIntegralPointOfAlgebraicDomain
import Theorems.hex_8c.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FourB_IntegralPointOfAlgebraicDomain_finiteDimensional_of_isFractionRing_922184a718b9
import Theorems.hex_65.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FourB_IntegralPointOfAlgebraicDomain_exists_place_d889eb29e356
import Theorems.hex_6a.hex_42.Thm_P2M_GroundTheory_Heights__Heights_FourB_IntegralPointOfAlgebraicDomain_isIntegralElem_iff_valued_le_one_b8a06fc3e582
import Theorems.hex_ec.hex_32.Thm_GroundTheory_Global_finite_adicCompletion
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
noncomputable section
open GroundTheory.Heights₂.Heights.FourB.IntegralPointOfAlgebraicDomain
open GroundTheory.Global GroundTheory.Global.AdicLiesOver
namespace GroundTheory.Heights₂.Heights.FourB.IntegralPointOfAlgebraicDomain
theorem _root_.solution : IntegralPointOfAlgebraicDomain.Statement := by
  intro F _ _ S _ _ _ _ v M ⟨hinj, halg, hM, hMv⟩
  let K := FractionRing S
  have hg : Function.Injective ((algebraMap S K).comp (algebraMap (𝓞 F) S)) :=
    (IsFractionRing.injective S K).comp hinj
  let _ : Algebra F K := (IsFractionRing.lift hg).toAlgebra
  have hc : ∀ r : 𝓞 F,
      algebraMap F K (algebraMap (𝓞 F) F r) = algebraMap S K (algebraMap (𝓞 F) S r) :=
    fun r ↦ IsFractionRing.lift_algebraMap hg r
  have : FiniteDimensional F K := finiteDimensional_of_isFractionRing (S := S) hc
  have : NumberField K := NumberField.of_module_finite F K
  have hOK : ∀ r : 𝓞 F, algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) r) =
      algebraMap S K (algebraMap (𝓞 F) S r) := fun r ↦ hc r
  obtain ⟨p, hpv, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hpM : algebraMap (𝓞 F) S p ∈ M := by
    rw [← Ideal.mem_comap, hMv]
    exact hpv
  have hx0 : algebraMap (𝓞 F) (𝓞 K) p ≠ 0 := by
    intro h
    have h' := hOK p
    rw [h, map_zero] at h'
    exact hp0 ((map_eq_zero_iff _ hg).1 h'.symm)
  obtain ⟨w, hw1, hw2⟩ := exists_place M _ hx0 _ hpM (hOK p).symm
  have : w.asIdeal.LiesOver v.asIdeal := by
    have hle : v.asIdeal ≤ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) := fun r hr ↦ by
      rw [Ideal.mem_comap, ← w.valuation_lt_one_iff_mem (K := K)]
      change w.valuation K (algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) r)) < 1
      rw [hOK r]
      exact hw2 _ (by rw [← Ideal.mem_comap, hMv]; exact hr)
    exact ⟨v.isMaximal.eq_of_le (Ideal.comap_isPrime _ w.asIdeal).ne_top hle⟩
  have hval : ∀ x : K, Valued.v (algebraMap K (w.adicCompletion K) x) = w.valuation K x :=
    fun x ↦ valuedAdicCompletion_eq_valuation' w x
  have hunit : ∀ a ∉ M, w.valuation K (algebraMap S K a) = 1 := by
    intro a ha
    obtain ⟨b, m, hm, hbm⟩ := hM.exists_inv ha
    refine le_antisymm (hw1 a) (not_lt.1 fun hlt ↦ ?_)
    have h1 : w.valuation K (algebraMap S K (b * a)) < 1 := by
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hw1 b)) hlt
    have h2 := (w.valuation K).map_add_lt h1 (hw2 m hm)
    rw [← map_add, hbm, map_one, map_one] at h2
    exact lt_irrefl _ h2
  have hyinj : Function.Injective ((algebraMap K (w.adicCompletion K)).comp (algebraMap S K)) :=
    (algebraMap K (w.adicCompletion K)).injective.comp (IsFractionRing.injective S K)
  refine ⟨w.adicCompletion K, inferInstance, inferInstance, finite_adicCompletion v w,
    (algebraMap K (w.adicCompletion K)).comp (algebraMap S K), ?_, hyinj, ?_, ?_, ?_⟩
  · ext r
    simp only [RingHom.comp_apply]
    rw [← hc r, AdicLiesOver.algebraMap_eq, adicCompletionMap_algebraMap]
  · intro a
    rw [isIntegralElem_iff_valued_le_one v w, RingHom.comp_apply, hval]
    exact hw1 a
  · intro a ha
    have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ M.zero_mem)
    have hy : (algebraMap K (w.adicCompletion K)).comp (algebraMap S K) a ≠ 0 :=
      (map_ne_zero_iff _ hyinj).2 ha0
    refine ⟨((algebraMap K (w.adicCompletion K)).comp (algebraMap S K) a)⁻¹, inv_mul_cancel₀ hy, ?_⟩
    rw [isIntegralElem_iff_valued_le_one v w, map_inv₀, RingHom.comp_apply, hval, hunit a ha,
      inv_one]
  · intro a ha b hb hint
    rw [isIntegralElem_iff_valued_le_one v w] at hint
    have h := congrArg Valued.v hb
    rw [map_mul, map_one, RingHom.comp_apply, hval] at h
    have h' := (mul_le_of_le_one_left zero_le hint).trans_lt (hw2 a ha)
    rw [h] at h'
    exact lt_irrefl _ h'
end GroundTheory.Heights₂.Heights.FourB.IntegralPointOfAlgebraicDomain
