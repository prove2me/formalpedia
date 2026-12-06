-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.descend
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:58:08.052629+00:00
-- url     : https://prove2.me/submissions/1ab62670-a7d3-4f8d-bf1a-1a9d62227583

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_3a.hex_ae.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_continuous_res
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
namespace PositivityTheory.Pf1.CLGD.K.CMDescent
section Restrict
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]
end Restrict
end PositivityTheory.Pf1.CLGD.K.CMDescent
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]
theorem solution [FiniteDimensional F E] (hint : ∀ x : Ω, IsIntegral F x → IsIntegral E x)
    (Y : IntermediateField F Ω) (hYE : ∀ e : E, algebraMap E Ω e ∈ Y)
    (Hp : Subgroup (Ω ≃ₐ[F] Ω)) [Hp.Normal] (hHo : IsOpen (Hp : Set (Ω ≃ₐ[F] Ω)))
    (hHs : Group.IsSolvable ((Ω ≃ₐ[F] Ω) ⧸ Hp)) (hsup : Hp ⊔ Y.fixingSubgroup = ⊤)
    (N : Subgroup (Ω ≃ₐ[E] Ω)) (hN : ∀ σ : Ω ≃ₐ[E] Ω, res F σ ∈ Y.fixingSubgroup → σ ∈ N) :
    IsOpen ((Hp.comap (res F (E := E) (Ω := Ω)) : Subgroup (Ω ≃ₐ[E] Ω)) : Set (Ω ≃ₐ[E] Ω)) ∧
      Group.IsSolvable ((Ω ≃ₐ[E] Ω) ⧸ Hp.comap (res F (E := E) (Ω := Ω))) ∧ Hp.comap (res F (E := E) (Ω := Ω)) ⊔ N = ⊤ := by
  refine ⟨hHo.preimage (continuous_res F hint), ?_, ?_⟩
  · let φ : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[F] Ω) ⧸ Hp := (QuotientGroup.mk' Hp).comp (res F)
    have hker : φ.ker = Hp.comap (res F (E := E) (Ω := Ω)) := by
      ext σ
      simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    exact Group.isSolvable_of_isSolvable_injective (f := (QuotientGroup.kerLift φ).comp
      (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom)
      ((QuotientGroup.kerLift_injective φ).comp (QuotientGroup.quotientMulEquivOfEq hker.symm).injective)
  · rw [eq_top_iff]
    intro g _
    have hg : res F g ∈ Hp ⊔ Y.fixingSubgroup := hsup ▸ Subgroup.mem_top _
    obtain ⟨h, hh, n, hn, hhn⟩ := Subgroup.mem_sup_of_normal_left.1 hg
    have hnE : ∀ e : E, n (algebraMap E Ω e) = algebraMap E Ω e := fun e ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hn _ (hYE e)
    let n' := liftE F n hnE
    have hn' : n' ∈ N := hN n' (by rw [res_liftE]; exact hn)
    have hgn : g * n'⁻¹ ∈ Hp.comap (res F (E := E) (Ω := Ω)) := by
      rw [Subgroup.mem_comap, map_mul, map_inv, res_liftE, ← hhn, mul_inv_cancel_right]
      exact hh
    have := Subgroup.mul_mem_sup hgn hn'
    simpa using this
