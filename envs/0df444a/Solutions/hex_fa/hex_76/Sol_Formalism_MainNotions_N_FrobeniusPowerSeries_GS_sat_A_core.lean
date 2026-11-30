-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.GS.sat_A_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:43:44.815615+00:00
-- url     : https://prove2.me/submissions/ae5db2f5-b881-4ec2-878a-6c4f0b120494

import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Theorems.hex_9c.hex_f4.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_peel
import Theorems.hex_89.hex_b3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_dist_piPs
import Theorems.hex_bb.hex_1f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_cancel_l
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable {W : LocWach PD LL O v n} [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.GS
theorem _root_.solution (hR : RD W) (hp0 : ((PD.p : ℕ) : O) ≠ 0) {f z y : LetA O n} (hf : f ∈ PiPs W)
    (hy : y ∈ W.AΔ) (k : ℕ) (hky : lA W ^ k * z = f * y) : ∃ y' ∈ W.AΔ, z = f * y' := by
  have memΔ : ∀ a : LetA O n, a ∈ W.AΔ ↔ ∀ δ ∈ W.DelF, W.γA δ a = a := fun _ => Iff.rfl
  have hγ : ∀ (g : W.Gam) (a : LetA O n) (i : ZMod n), W.γA g a i = W.γ₀ g (a i) :=
    fun _ _ _ => rfl
  have hcomm : ∀ (g : W.Gam) (a : LetA O n), W.γA g (W.φA a) = W.φA (W.γA g a) :=
    fun g a => funext fun i => (W.γ₀_comm g (a (i - 1))).symm
  have hcommP : ∀ (m : ℕ) (g : W.Gam) (a : LetA O n),
      W.γA g ((W.φA ^ m) a) = (W.φA ^ m) (W.γA g a) := by
    intro m
    induction m with
    | zero => intro g a; rfl
    | succ m ih =>
      intro g a
      rw [pow_succ, AlgHom.mul_apply, AlgHom.mul_apply, ih, hcomm]
  have hS : ∀ δ' ∈ W.DelF, ∀ x : PowerSeries O,
      W.γ₀ δ' (∑ δ ∈ W.DelF, W.γ₀ δ x) = ∑ δ ∈ W.DelF, W.γ₀ δ x := by
    intro δ' hδ' x
    rw [map_sum]
    refine Finset.sum_nbij' (fun δ => δ' * δ) (fun δ => δ'⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      try simp only [Finset.mem_coe] at ha ⊢
      show δ' * a ∈ W.DelF
      rw [W.DelF_def] at hδ' ha ⊢
      obtain ⟨k₁, hk₁, h₁⟩ := hδ'
      obtain ⟨k₂, hk₂, h₂⟩ := ha
      exact ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, by
        rw [mul_pow, pow_mul, h₁, one_pow, one_mul, mul_comm k₁ k₂, pow_mul, h₂, one_pow]⟩
    · intro a ha
      try simp only [Finset.mem_coe] at ha ⊢
      show δ'⁻¹ * a ∈ W.DelF
      rw [W.DelF_def] at hδ' ha ⊢
      obtain ⟨k₁, hk₁, h₁⟩ := hδ'
      obtain ⟨k₂, hk₂, h₂⟩ := ha
      exact ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, by
        rw [mul_pow, inv_pow, pow_mul, h₁, one_pow, inv_one, one_mul, mul_comm k₁ k₂, pow_mul, h₂,
          one_pow]⟩
    · intro a _
      exact inv_mul_cancel_left δ' a
    · intro a _
      exact mul_inv_cancel_left δ' a
    · intro a _
      simp only [map_mul, AlgHom.mul_apply]
  have hπ₀ : W.π₀ ∈ W.AΔ := by
    rw [memΔ]
    intro δ hδ
    funext i
    rw [hγ]
    show W.γ₀ δ W.π₀₁ = W.π₀₁
    unfold Formalism.BasicNotions.LocWach.π₀₁
    rw [map_add, map_sub, map_one, map_natCast, hS δ hδ]
  have hps : ∀ m, ps W m ∈ W.AΔ := by
    intro m
    rw [memΔ]
    intro δ hδ
    show W.γA δ ((W.φA ^ m) (qA W)) = (W.φA ^ m) (qA W)
    rw [hcommP, qA, lA, map_add, map_natCast, (memΔ _).1 hπ₀ δ hδ]
  have hPi : PiPs W ≤ W.AΔ.toSubmonoid := by
    unfold PiPs
    rw [Submonoid.closure_le]
    rintro x (rfl | ⟨m, rfl⟩)
    · exact hπ₀
    · exact hps m
  have hfΔ : f ∈ W.AΔ := hPi hf
  have hzΔ : ∀ δ ∈ W.DelF, W.γA δ z = z := by
    intro δ hδ
    refine cancel_l (W := W) hp0 k ?_
    have h1 : W.γA δ (lA W ^ k * z) = lA W ^ k * z := by
      rw [hky]
      exact (memΔ _).1 (W.AΔ.mul_mem hfΔ hy) δ hδ
    rw [map_mul, map_pow] at h1
    rw [lA] at h1 ⊢
    rw [map_natCast] at h1
    exact h1
  have hfne : ∀ i, f i ≠ 0 := fun i h0 => dist_piPs hR hf i (by rw [h0, map_zero])
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have hpC : ((PD.p : ℕ) : PowerSeries O) = C (u : O) * C ϖ ^ e := by
    rw [← map_pow, ← map_mul, ← hu, map_natCast]
  have hcomp : ∀ i, ∃ t : PowerSeries O, z i = f i * t := by
    intro i
    have hi := congrFun hky i
    simp only [Pi.mul_apply, Pi.pow_apply, lA, Pi.natCast_apply] at hi
    obtain ⟨t, ht⟩ := peel hϖ (dist_piPs hR hf i) (e * k) (C (u : O) ^ k * z i) (y i) (by
      rw [← hi, hpC]
      ring)
    refine ⟨C ((u⁻¹ : Oˣ) : O) ^ k * t, ?_⟩
    calc z i = C ((u⁻¹ : Oˣ) : O) ^ k * (C (u : O) ^ k * z i) := by
          rw [← mul_assoc, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow, one_mul]
      _ = f i * (C ((u⁻¹ : Oˣ) : O) ^ k * t) := by rw [ht]; ring
  choose t ht using hcomp
  have hzt : z = f * t := funext fun i => ht i
  refine ⟨t, ?_, hzt⟩
  rw [memΔ]
  intro δ hδ
  have hfy : f * W.γA δ t = f * t := by
    have h2 := hzΔ δ hδ
    rw [hzt, map_mul, (memΔ _).1 hfΔ δ hδ] at h2
    exact h2
  funext i
  exact mul_left_cancel₀ (hfne i) (congrFun hfy i)
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
