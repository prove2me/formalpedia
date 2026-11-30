-- Prove2me | solution 1 for GlobalTheory.CayleyChoice.isDS_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:27:37.984059+00:00
-- url     : https://prove2.me/submissions/96913c60-27af-4765-955f-4b6f7391f9ae

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_03.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsIsCayleyUIff
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Theorems.hex_81.hex_70.Thm_GlobalTheory_CayleyChoice_Kset_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.CayleyChoice
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
open Matrix MeasureTheory Finset in
open scoped InnerProductSpace ENNReal in
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} in
private theorem mul_mem_UJset_jet_harmonics {a b : Matrix (Fin n) (Fin n) ℂ}
    (ha : a ∈ _root_.PI.UpqRep.UJset ε) (hb : b ∈ _root_.PI.UpqRep.UJset ε) : a * b ∈ _root_.PI.UpqRep.UJset ε := by
  have ha' : aᴴ * _root_.PI.UpqRep.Jm ε * a = _root_.PI.UpqRep.Jm ε := ha
  have hb' : bᴴ * _root_.PI.UpqRep.Jm ε * b = _root_.PI.UpqRep.Jm ε := hb
  show (a * b)ᴴ * _root_.PI.UpqRep.Jm ε * (a * b) = _root_.PI.UpqRep.Jm ε
  rw [conjTranspose_mul, show bᴴ * aᴴ * _root_.PI.UpqRep.Jm ε * (a * b) = bᴴ * (aᴴ * _root_.PI.UpqRep.Jm ε * a) * b by
    simp only [Matrix.mul_assoc], ha', hb']
open Matrix MeasureTheory Finset in
open scoped InnerProductSpace ENNReal in
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} in
private theorem isKTypeOf_map_of_intertwining {σ₁ σ₂ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (e : H ≃ₗ[ℂ] H)
    (he : ∀ k ∈ _root_.PI.UpqRep.Kset ε, ∀ x, σ₂ k (e x) = e (σ₁ k x)) {μ : Fin n → ℝ} {S : Submodule ℂ H}
    (hS : _root_.PI.UpqRep.IsKTypeOf ε σ₁ μ S) : _root_.PI.UpqRep.IsKTypeOf ε σ₂ μ (S.map (e : H →ₗ[ℂ] H)) := by
  obtain ⟨hfin, hinv, hirr, ⟨v, hvS, hv0, hvw⟩, hmax⟩ := hS
  have inv_map : ∀ T : Submodule ℂ H, _root_.PI.UpqRep.IsKStableOn ε σ₁ T →
      _root_.PI.UpqRep.IsKStableOn ε σ₂ (T.map (e : H →ₗ[ℂ] H)) := by
    intro T hT k hk y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨σ₁ k x, hT k hk x hx, (he k hk x).symm⟩
  have inv_comap : ∀ T : Submodule ℂ H, _root_.PI.UpqRep.IsKStableOn ε σ₂ T →
      _root_.PI.UpqRep.IsKStableOn ε σ₁ (T.comap (e : H →ₗ[ℂ] H)) := by
    intro T hT k hk x hx
    show e (σ₁ k x) ∈ T
    rw [← he k hk x]
    exact hT k hk _ hx
  have wt : ∀ (ν : Fin n → ℝ) (x : H), _root_.PI.UpqRep.IsWtOn (_root_.PI.UpqRep.Kset ε) σ₁ ν x →
      _root_.PI.UpqRep.IsWtOn (_root_.PI.UpqRep.Kset ε) σ₂ ν (e x) := by
    intro ν x hx θ hθ
    rw [he _ hθ, hx θ hθ, map_smul]
  have wt' : ∀ (ν : Fin n → ℝ) (x : H), _root_.PI.UpqRep.IsWtOn (_root_.PI.UpqRep.Kset ε) σ₂ ν (e x) →
      _root_.PI.UpqRep.IsWtOn (_root_.PI.UpqRep.Kset ε) σ₁ ν x := by
    intro ν x hx θ hθ
    apply e.injective
    rw [← he _ hθ, hx θ hθ, map_smul]
  refine ⟨?_, inv_map S hinv, ?_, ⟨e v, ⟨v, hvS, rfl⟩, by simpa using hv0, wt μ v hvw⟩, ?_⟩
  · haveI := hfin
    infer_instance
  · intro T hT hTinv
    have hle : T.comap (e : H →ₗ[ℂ] H) ≤ S := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hT hx
      rwa [← e.injective hxy]
    rcases hirr _ hle (inv_comap T hTinv) with h | h
    · left
      rw [eq_bot_iff]
      intro y hy
      have hy' : e.symm y ∈ T.comap (e : H →ₗ[ℂ] H) := by simpa using hy
      rw [h, Submodule.mem_bot] at hy'
      simpa using congrArg e hy'
    · right
      refine le_antisymm hT ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← h] at hx
      exact hx
  · intro ν y hy hy0 hyw
    obtain ⟨x, hx, rfl⟩ := hy
    exact hmax ν x hx (by rintro rfl; simp at hy0) (wt' ν x hyw)
end GlobalTheory.CayleyChoice
end
end

set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CayleyChoice
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.CayleyChoice
namespace _root_.GlobalTheory.CayleyChoice
theorem _root_.solution {lam : Fin n → ℝ} (hσ : _root_.PI.UpqRep.IsDS ε lam σ)
    {u u' : Matrix (Fin n) (Fin n) ℂ}
    (hu : u ∈ _root_.PI.UpqRep.UJset ε) (hu' : u' ∈ _root_.PI.UpqRep.UJset ε) (h1 : u * u' = 1) :
    _root_.PI.UpqRep.IsDS ε lam (fun g => σ (u' * g * u)) := by
  obtain ⟨hc, hnt, ⟨⟨h1σ, hmul⟩, hiso, hcont⟩, hirr, hL2, ⟨S, hS⟩, hmin⟩ := hσ
  have hu'u : u' * u = 1 := mul_eq_one_comm.mp h1
  have conj_mem : ∀ {g}, g ∈ _root_.PI.UpqRep.UJset ε → u' * g * u ∈ _root_.PI.UpqRep.UJset ε := fun hg =>
    mul_mem_UJset_jet_harmonics (mul_mem_UJset_jet_harmonics hu' hg) hu
  have hAB : ∀ x, σ u (σ u' x) = x := by
    intro x
    rw [← ContinuousLinearMap.comp_apply, ← hmul _ hu _ hu', h1, h1σ]
    rfl
  have hBA : ∀ x, σ u' (σ u x) = x := by
    intro x
    rw [← ContinuousLinearMap.comp_apply, ← hmul _ hu' _ hu, hu'u, h1σ]
    rfl
  have hconj : ∀ g ∈ _root_.PI.UpqRep.UJset ε, ∀ x, σ (u' * g * u) x = σ u' (σ g (σ u x)) := by
    intro g hg x
    rw [hmul _ (mul_mem_UJset_jet_harmonics hu' hg) _ hu, hmul _ hu' _ hg]
    rfl
  have hinner : ∀ x y, ⟪σ u x, σ u y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    let L : H →ₗᵢ[ℂ] H := ⟨(σ u : H →ₗ[ℂ] H), hiso u hu⟩
    exact L.inner_map_map x y
  let e : H ≃ₗ[ℂ] H :=
    { toLinearMap := (σ u' : H →ₗ[ℂ] H)
      invFun := σ u
      left_inv := hAB
      right_inv := hBA }
  have he : ∀ k ∈ _root_.PI.UpqRep.Kset ε, ∀ x, σ (u' * k * u) (e x) = e (σ k x) := by
    intro k hk x
    show σ (u' * k * u) (σ u' x) = σ u' (σ k x)
    rw [hconj k (_root_.GlobalTheory.CayleyChoice.Kset_sub hk), hAB]
  have he' : ∀ k ∈ _root_.PI.UpqRep.Kset ε, ∀ x, σ k (e.symm x) = e.symm (σ (u' * k * u) x) := by
    intro k hk x
    show σ k (σ u x) = σ u (σ (u' * k * u) x)
    rw [hconj k (_root_.GlobalTheory.CayleyChoice.Kset_sub hk), hAB]
  refine ⟨hc, hnt, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ⟨_, isKTypeOf_map_of_intertwining e he hS⟩, ?_⟩
  · show σ (u' * 1 * u) = 1
    rw [Matrix.mul_one, hu'u, h1σ]
  · intro a ha b hb
    show σ (u' * (a * b) * u) = σ (u' * a * u) ∘SL σ (u' * b * u)
    rw [← hmul _ (conj_mem ha) _ (conj_mem hb)]
    congr 1
    rw [show u' * a * u * (u' * b * u) = u' * a * (u * u') * b * u by
      simp only [Matrix.mul_assoc], h1, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  · intro g hg v
    exact hiso _ (conj_mem hg) v
  · intro v
    exact (hcont v).comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      (fun g hg => conj_mem hg)
  · intro T hTc hTinv
    have hT'c : IsClosed (↑(T.comap (σ u' : H →ₗ[ℂ] H)) : Set H) :=
      hTc.preimage (σ u').continuous
    have hT'inv : ∀ g ∈ _root_.PI.UpqRep.UJset ε, ∀ x ∈ T.comap (σ u' : H →ₗ[ℂ] H),
        σ g x ∈ T.comap (σ u' : H →ₗ[ℂ] H) := by
      intro g hg x hx
      have hx' : σ u' x ∈ T := hx
      show σ u' (σ g x) ∈ T
      have := hTinv g hg (σ u' x) hx'
      rw [show σ u' (σ g x) = σ (u' * g * u) (σ u' x) by rw [hconj g hg, hAB]]
      exact this
    rcases hirr _ hT'c hT'inv with h | h
    · left
      rw [eq_bot_iff]
      intro y hy
      have hmem : σ u y ∈ T.comap (σ u' : H →ₗ[ℂ] H) := by
        show σ u' (σ u y) ∈ T
        rwa [hBA]
      rw [h, Submodule.mem_bot] at hmem
      rw [Submodule.mem_bot, ← hBA y, hmem, map_zero]
    · right
      rw [eq_top_iff]
      intro y _
      have hmem : σ u y ∈ T.comap (σ u' : H →ₗ[ℂ] H) := by
        rw [h]
        exact Submodule.mem_top
      have hmem' : σ u' (σ u y) ∈ T := hmem
      rwa [hBA] at hmem'
  · intro v w
    have key := hL2 (σ u v) (σ u w)
    convert key using 1
    funext g
    have hg : ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) ∈ _root_.PI.UpqRep.UJset ε := g.2
    show ⟪w, σ (u' * _ * u) v⟫_ℂ = ⟪σ u w, σ _ (σ u v)⟫_ℂ
    rw [hconj _ hg, ← hinner, hAB]
  · intro μ T hT
    exact hmin μ _ (isKTypeOf_map_of_intertwining e.symm he' hT)
end _root_.GlobalTheory.CayleyChoice
end GlobalTheory.CayleyChoice
