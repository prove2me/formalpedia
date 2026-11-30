-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.lemmaDN0_of_admits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:03.678768+00:00
-- url     : https://prove2.me/submissions/cdb8a9bf-258d-4be3-9fc5-69c76ef406b3

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_ee.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_XDvdLevCQ
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
import Definitions.hex_38.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfMemSum
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Theorems.hex_5f.hex_fd.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ__D_smulA_f36fb5a3786a
import Theorems.hex_56.hex_00.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_delF_mul
import Theorems.hex_a2.hex_88.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_delF_inv
import Theorems.hex_4e.hex_f1.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_ninQbP_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
theorem _root_.solution [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (hP4 : Formalism.MainNotions.DeltaInvariantLattices.P4W W Pt) (hP5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hPt : Formalism.MainNotions.LiftingTheory.CaseA W → 11 ≤ PD.p → ∀ (i : ZMod n) (ζ : LL), IsPrimitiveRoot ζ PD.p →
      ∃ τ : K →ₐ[Qp] LL, Formalism.MainNotions.LiftingTheory.Over W τ i ∧ Pt i ζ τ)
    (hpm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) : Formalism.MainNotions.N.Pv.LocalLengthBound.LemmaDN0 W := by
  unfold Formalism.MainNotions.N.Pv.LocalLengthBound.LemmaDN0
  intro d T₁ T₂ F b S η m hS hm i hi x hx
  have hπ : W.π₀ ∈ W.AΔ := by
    unfold LocWach.AΔ
    show ∀ δ ∈ W.DelF, W.γA δ W.π₀ = W.π₀
    intro δ hδ
    unfold LocWach.π₀ LocWach.π₀₁
    funext j
    show W.γ₀ δ (1 - (PD.p : PowerSeries O) + ∑ δ' ∈ W.DelF, W.γ₀ δ' (1 + PowerSeries.X)) =
      1 - (PD.p : PowerSeries O) + ∑ δ' ∈ W.DelF, W.γ₀ δ' (1 + PowerSeries.X)
    rw [map_add, map_sub, map_one, map_natCast, map_sum]
    congr 1
    simp only [← AlgHom.mul_apply, ← map_mul]
    exact Finset.sum_nbij' (fun x => δ * x) (fun x => δ⁻¹ * x)
      (fun a ha => delF_mul W hδ ha) (fun a ha => delF_mul W (delF_inv W hδ) ha)
      (fun a _ => inv_mul_cancel_left δ a) (fun a _ => mul_inv_cancel_left δ a) (fun a _ => rfl)
  have hqp : Formalism.MainNotions.LiftingTheory.qp W ∈ W.AΔ := by
    unfold Formalism.MainNotions.LiftingTheory.qp
    exact W.AΔ.add_mem hπ (W.AΔ.natCast_mem _)
  have hN := ninQbP_of W hE hC hQ Pt hP4 hP5 hP9 hPt hpm
  unfold Formalism.MainNotions.RamifiedCoefficientChains.S9.LD.NinQbP at hN
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hN d T₁ T₂ F b S η m hS hm i hi x hx)
  rw [LinearMap.smul_apply, LinearMap.id_apply] at hyx
  have hx' : x ∈ W.N T₂ ∧ ((letE i : LetA O n) • x = x ∧ ∀ δ ∈ W.DelF, W.γD T₂ δ x = x) := hx
  obtain ⟨hxN, hxe, hxΔ⟩ := hx'
  obtain ⟨t, ht⟩ : ∃ t : LetA O n,
      t = ∑ k ∈ Finset.range S, (PD.p : LetA O n) ^ k * Formalism.MainNotions.LiftingTheory.qp W ^ (S - 1 - k) := ⟨_, rfl⟩
  have hgeom : (PD.p : LetA O n) ^ S = Formalism.MainNotions.LiftingTheory.qp W ^ S - t * W.π₀ := by
    have h1 := geom_sum₂_mul (PD.p : LetA O n) (Formalism.MainNotions.LiftingTheory.qp W) S
    have h2 : (PD.p : LetA O n) - Formalism.MainNotions.LiftingTheory.qp W = -W.π₀ := by
      unfold Formalism.MainNotions.LiftingTheory.qp
      ring
    rw [h2, ← ht] at h1
    linear_combination (-1 : LetA O n) * h1
  have htA : t ∈ W.AΔ := by
    rw [ht]
    exact W.AΔ.sum_mem (fun k _ => W.AΔ.mul_mem (W.AΔ.pow_mem (W.AΔ.natCast_mem _) _) (W.AΔ.pow_mem hqp _))
  have htΔ : ∀ δ ∈ W.DelF, W.γA δ t = t := by
    exact htA
  have hz : -(t • x) ∈ NDl W T₂ i := by
    show _ ∈ W.N T₂ ∧ ((letE i : LetA O n) • -(t • x) = -(t • x) ∧
      ∀ δ ∈ W.DelF, W.γD T₂ δ (-(t • x)) = -(t • x))
    refine ⟨(W.N T₂).neg_mem ((W.N T₂).smul_mem t hxN), ?_, fun δ hδ => ?_⟩
    · rw [smul_neg, smul_comm, hxe]
    · rw [map_neg, γD_smulA W T₂, htΔ δ hδ, hxΔ δ hδ]
  have heq : ((PD.p : O) ^ S) • x = W.π₀ • (-(t • x)) + Formalism.MainNotions.LiftingTheory.qp W ^ (b i + S) • y := by
    rw [← algebraMap_smul (LetA O n) ((PD.p : O) ^ S) x, map_pow, map_natCast, hgeom, ← hyx]
    simp only [smul_neg, smul_smul, ← neg_smul, ← add_smul]
    congr 1
    ring
  rw [heq]
  exact Submodule.add_mem_sup
    (Submodule.mem_map.mpr ⟨_, hz, by rw [LinearMap.smul_apply, LinearMap.id_apply]⟩)
    (Submodule.mem_map.mpr ⟨y, hy, by rw [LinearMap.smul_apply, LinearMap.id_apply]⟩)
end Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
