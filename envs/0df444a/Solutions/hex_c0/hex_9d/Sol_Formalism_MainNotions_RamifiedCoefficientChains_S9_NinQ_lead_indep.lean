-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.lead_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:56:36.631476+00:00
-- url     : https://prove2.me/submissions/adf3d715-3ac0-46e1-a23d-501429e282fc

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_ee.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_XDvdLevCQ
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
import Definitions.hex_38.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfMemSum
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Theorems.hex_9e.hex_ec.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ__D_smulA_0a30ff465791
import Theorems.hex_06.hex_d3.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ__A_letE_b458b11deac2
import Theorems.hex_92.hex_fa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_levN_letE
import Theorems.hex_d0.hex_df.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_lev_q_X_mul
import Theorems.hex_54.hex_fb.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_Q_eq_q
import Theorems.hex_3f.hex_ff.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_coeff_Xpow_mul_lt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e8.hex_ad.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_finrank_DcrisL
import Theorems.hex_6a.hex_be.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Conv_conv_lead
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_eb.hex_bf.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_RankN_card_basis_eq
import Theorems.hex_10.hex_92.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_RankN_finrank_lat
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_b7.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__V_inj_6bf9b1f06651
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
theorem _root_.solution [IsDomain O] [IsFractionRing O LL] (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (hK : Function.Bijective (algebraMap K₀ K)) (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (hP4 : Formalism.MainNotions.DeltaInvariantLattices.p4 W Pt T) (i : ZMod n) (ζ : LL)
    (τ : K →ₐ[Qp] LL) (hτ : Formalism.MainNotions.LiftingTheory.Over W τ i) (hPt : Pt i ζ τ)
    (hζ : IsPrimitiveRoot ζ PD.p) (hp2 : 2 ≤ PD.p) (hp0 : ((PD.p : ℕ) : LL) ≠ 0) (hs : W.s = 1)
    {r : ℕ} (bb : Fin r → W.DD T) (hbN : ∀ a, bb a ∈ W.N T)
    (huniq : ∀ x ∈ W.N T, ∃! c : Fin r → LetA O n, x = ∑ a, c a • bb a) (M : ℕ)
    (hpa : ∀ a, W.Q ^ M • W.φD T ((letE (i - 1) : LetA O n) • bb a) ∈ W.N T) :
    LinearIndependent LL (fun a => W.levN T i ζ ⟨_, hpa a⟩ (M : ℤ)) := by
  classical
  obtain ⟨u, hu, hu0⟩ := lev_q_X_mul W i ζ hζ hp2 hp0
  have hlevQ : ∀ k : ℕ, W.lev i ζ (W.Q ^ k) = PowerSeries.X ^ k * u ^ k := by
    intro k; rw [map_pow, Q_eq_q W hs, hu, mul_pow]
  set d : Fin r → T.V ⊗[Qp] BdR := fun a => W.levN T i ζ ⟨_, hpa a⟩ (M : ℤ) with hd
  have hxa : ∀ a, ((letE (i - 1) : LetA O n) • bb a) ∈ W.N T := fun a => (W.N T).smul_mem _ (hbN a)
  have hDa : ∀ a (j : ℤ), W.levN T i ζ ⟨_, hpa a⟩ j ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i ∧
      (j < M → W.levN T i ζ ⟨_, hpa a⟩ j = 0) :=
    fun a j => (hP4.2 i ζ τ hPt).1.1 ⟨_, hxa a⟩ M (hpa a) j
  have hspan : Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i ≤ Submodule.span LL (Set.range d) := by
    rw [← (hP4.2 i ζ τ hPt).1.2, Submodule.span_le]
    rintro w ⟨x, k, hk, rfl⟩
    obtain ⟨c, hc, -⟩ := huniq x x.2
    have hz : W.Q ^ M • (W.Q ^ k • W.φD T x) ∈ W.N T := (W.N T).smul_mem _ hk

    have e1 : W.levN T i ζ ⟨_, hz⟩ ((M : ℤ) + k) =
        (PowerSeries.constantCoeff u) ^ M • W.levN T i ζ ⟨_, hk⟩ k := by
      have hsub : (⟨_, hz⟩ : ↥(W.N T)) = W.Q ^ M • (⟨_, hk⟩ : ↥(W.N T)) := rfl
      rw [hsub, W.levN_smul]
      have := Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.conv_lead (W.lev i ζ (W.Q ^ M)) (W.levN T i ζ ⟨_, hk⟩) k
        (fun j hj => ((hP4.2 i ζ τ hPt).1.1 x k hk j).2 hj) M
        (fun j hj => by rw [hlevQ]; exact coeff_Xpow_mul_lt M j hj _)
      rw [add_comm] at this
      unfold Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.conv at this
      rw [this, hlevQ, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]

    have hsum : (letE i : LetA O n) • (W.Q ^ M • (W.Q ^ k • W.φD T x)) =
        ∑ a, (W.Q ^ k * W.φA (c a)) • (W.Q ^ M • W.φD T ((letE (i - 1) : LetA O n) • bb a)) := by
      have hφ : (letE i : LetA O n) • W.φD T x =
          ∑ a, W.φA (c a) • W.φD T ((letE (i - 1) : LetA O n) • bb a) := by
        rw [← φA_letE W i, ← φD_smulA, hc, Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul, mul_comm, ← smul_smul, φD_smulA]
      rw [smul_comm _ (W.Q ^ M), smul_comm _ (W.Q ^ k), hφ, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [smul_smul]
      congr 1
      ring
    have hz' : (letE i : LetA O n) • (W.Q ^ M • (W.Q ^ k • W.φD T x)) ∈ W.N T := (W.N T).smul_mem _ hz
    have e2 : W.levN T i ζ ⟨_, hz⟩ ((M : ℤ) + k) =
        ∑ a, PowerSeries.coeff k (W.lev i ζ (W.Q ^ k * W.φA (c a))) • d a := by
      rw [← levN_letE W T i ζ ⟨_, hz⟩ hz']
      have hsub : (⟨_, hz'⟩ : ↥(W.N T)) = ∑ a, (W.Q ^ k * W.φA (c a)) • (⟨_, hpa a⟩ : ↥(W.N T)) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact hsum
      rw [hsub, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [W.levN_smul]
      have := Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.conv_lead (W.lev i ζ (W.Q ^ k * W.φA (c a))) (W.levN T i ζ ⟨_, hpa a⟩) M
        (fun j hj => (hDa a j).2 hj) k
        (fun j hj => by rw [map_mul, hlevQ, mul_assoc]; exact coeff_Xpow_mul_lt k j hj _)
      unfold Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.conv at this
      rw [this]
    have hne : (PowerSeries.constantCoeff u) ^ M ≠ 0 := pow_ne_zero _ hu0
    have : W.levN T i ζ ⟨_, hk⟩ (k : ℤ) = ((PowerSeries.constantCoeff u) ^ M)⁻¹ •
        ∑ a, PowerSeries.coeff k (W.lev i ζ (W.Q ^ k * W.φA (c a))) • d a := by
      rw [← e2, e1, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
  have hcard : Fintype.card (Fin r) = finrank LL ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i) := by
    rw [Fintype.card_fin, Formalism.MainNotions.RamifiedCoefficientChains.S9.RankN.card_basis_eq W T hT bb hbN huniq,
      Formalism.MainNotions.RamifiedCoefficientChains.S9.RankN.finrank_lat, Formalism.MainNotions.DeltaInvariantLattices.ιDi,
      ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Formalism.MainNotions.N.Pv.LocalLengthBound.rk_ιV_inj PD) _),
      Formalism.MainNotions.N.Pv.LocalLengthBound.rk_finrank_DcrisL W hK hQ T hT]
  let d' : Fin r → ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i) := fun a => ⟨d a, (hDa a M).1⟩
  have hsp' : ⊤ ≤ Submodule.span LL (Set.range d') := by
    rintro ⟨y, hy⟩ -
    have h1 := hspan hy
    have h2 : Set.range d = (Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i).subtype '' Set.range d' := by
      rw [← Set.range_comp]; rfl
    rw [h2, ← Submodule.map_span] at h1
    obtain ⟨y', hy', hyy⟩ := h1
    have : y' = ⟨y, hy⟩ := Subtype.ext hyy
    rw [← this]; exact hy'
  exact (linearIndependent_of_top_le_span_of_card_eq_finrank hsp' hcard).map'
    (Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i).subtype (Submodule.ker_subtype _)
end Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
