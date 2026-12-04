-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.annX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:05:30.254742+00:00
-- url     : https://prove2.me/submissions/5cf0ef68-bc7c-431a-82dc-8c2b792e0054

import Mathlib
import Definitions.hex_d5.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ContinuousTrESymm
import Definitions.hex_48.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiffProd
import Definitions.hex_ec.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdTr
import Theorems.hex_ab.hex_f1.Thm_Formalism_L2_SG_Pf_NcVal_TrW_sc_eq
import Theorems.hex_d9.hex_f0.Thm_P2M_Formalism_L2_SG_Pf_NcVal_TrW_oev_smul__6135d5158f2d
import Theorems.hex_03.hex_e1.Thm_Formalism_L2_SG_Pf_NcVal_TrW_one_mem
import Theorems.hex_b4.hex_66.Thm_Formalism_L2_SG_Pf_NcVal_TrW_mul_mem
import Theorems.hex_77.hex_09.Thm_Formalism_L2_SG_Pf_NcVal_TrW_trace_mem
import Theorems.hex_55.hex_d2.Thm_Formalism_L2_SG_Pf_NcVal_TrW_dual_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open TrW
namespace Formalism.L2.SG.Pf.NcVal
theorem _root_.solution {D : D7} (X : HidaSetting D) (ψ : AddChar (AF X.B.I.F) ℂ) (hC : CondAll) : AnnX X ψ := by
  intro hψ hstd v y
  obtain ⟨hun, htr, hdeg, hfix⟩ := X.B.I.cm
  let σ : X.B.I.E →ₐ[X.B.I.F] X.B.I.E :=
    { toRingHom := starRingEnd X.B.I.E
      commutes' := fun a => (hfix _).mpr ⟨a, rfl⟩ }
  have hinv : ∀ a, σ (σ a) = a := fun a => star_star a
  obtain ⟨Q, hQmax, hQv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 X.B.I.E) v.asIdeal
    (by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have h1 : algebraMap (𝓞 X.B.I.E) X.B.I.E (algebraMap (𝓞 X.B.I.F) (𝓞 X.B.I.E) x) = 0 := by
        rw [hx, map_zero]
      rw [← IsScalarTower.algebraMap_apply (𝓞 X.B.I.F) (𝓞 X.B.I.E) X.B.I.E,
        IsScalarTower.algebraMap_apply (𝓞 X.B.I.F) X.B.I.F X.B.I.E] at h1
      have h2 : algebraMap (𝓞 X.B.I.F) X.B.I.F x = 0 :=
        (algebraMap X.B.I.F X.B.I.E).injective (by rw [h1, map_zero])
      have h3 : x = 0 := RingOfIntegers.coe_eq_zero_iff.mp h2
      rw [h3]
      exact v.asIdeal.zero_mem)
  obtain ⟨θ, t, ht, hθt⟩ := hun.2.2 Q hQmax
  have ht' : (t : X.B.I.E) = star (θ : X.B.I.E) := ht
  have hσθ : σ (θ : X.B.I.E) = t := ht'.symm
  have hnt : ∃ x, σ x ≠ x := by
    refine ⟨(θ : X.B.I.E), fun h => hθt ?_⟩
    have h1 : θ = t := RingOfIntegers.coe_injective (by
      have h' := h
      rw [hσθ] at h'
      exact h'.symm)
    rw [h1, sub_self]
    exact Q.zero_mem
  have hfixd : star (((θ : X.B.I.E) - t) ^ 2) = ((θ : X.B.I.E) - t) ^ 2 := by
    rw [star_pow, star_sub, ← ht', ht', star_star]
    ring
  obtain ⟨f, hf⟩ := (hfix _).mp hfixd
  have hfi : IsIntegral ℤ f := by
    have h1 := RingOfIntegers.isIntegral_coe ((θ - t) ^ 2)
    push_cast at h1
    rw [← hf] at h1
    exact (isIntegral_algebraMap_iff (algebraMap X.B.I.F X.B.I.E).injective).mp h1
  let e : 𝓞 X.B.I.F := ⟨f, hfi⟩
  have he : ((θ : X.B.I.E) - t) ^ 2 = algebraMap X.B.I.F X.B.I.E (e : X.B.I.F) := hf.symm
  have hev : e ∉ v.asIdeal := by
    intro hmem
    apply hθt
    rw [← hQv, Ideal.mem_comap] at hmem
    have h2 : algebraMap (𝓞 X.B.I.F) (𝓞 X.B.I.E) e = (θ - t) ^ 2 := by
      apply RingOfIntegers.coe_injective
      rw [← IsScalarTower.algebraMap_apply (𝓞 X.B.I.F) (𝓞 X.B.I.E) X.B.I.E,
        IsScalarTower.algebraMap_apply (𝓞 X.B.I.F) X.B.I.F X.B.I.E]
      push_cast
      exact he.symm
    rw [h2] at hmem
    exact hQmax.isPrime.mem_of_pow_mem 2 hmem
  have hlin : ∀ (c : Fv X.B.I.F v) (x w : Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E),
      Algebra.trace (Fv X.B.I.F v) _ (x * (algebraMap (Fv X.B.I.F v) _ c * w)) =
        c * Algebra.trace (Fv X.B.I.F v) _ (x * w) := by
    intro c x w
    rw [mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hCv := fun x => hC X.B.I.F htr ψ hψ hstd v x
  rw [sc_eq]
  constructor
  · intro h
    refine dual_mem v σ hinv hnt hdeg θ t hσθ e he hev _ (fun x hx => ?_)
    rw [hlin]
    refine (hCv _).mp (fun c hc => ?_)
    rw [mul_comm, ← hlin, ← Algebra.smul_def]
    rw [show x * (c • y) = c • x * y by rw [smul_mul_assoc, mul_smul_comm]]
    exact h _ (oev_smul' v hc hx)
  · intro h x hx
    have h1 : dV v * Algebra.trace (Fv X.B.I.F v) _ (x * y) ∈ v.adicCompletionIntegers X.B.I.F := by
      rw [← hlin]
      exact trace_mem v (mul_mem v hx h)
    have := (hCv _).mpr h1 1 (v.adicCompletionIntegers X.B.I.F).one_mem
    rwa [mul_one] at this
end Formalism.L2.SG.Pf.NcVal
