-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.coreLiftA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:51.452269+00:00
-- url     : https://prove2.me/submissions/8de626df-2602-4974-b375-c1a6f9ba6944

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_c3.hex_e2.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_H1fT
import Theorems.hex_79.hex_40.Thm_Formalism_MainNotions_LiftingTheory_liftb_LiftF_of
import Theorems.hex_da.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_liftb_ns
import Theorems.hex_54.hex_fb.Thm_Formalism_MainNotions_LiftingTheory_liftb_neZero
import Theorems.hex_ea.hex_e8.Thm_Formalism_MainNotions_LiftingTheory_liftb_mx_eq
import Theorems.hex_1c.hex_63.Thm_Formalism_MainNotions_LiftingTheory_liftb_jl
import Theorems.hex_f2.hex_a6.Thm_Formalism_MainNotions_LiftingTheory_liftb_good_of
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LiftingTheory_liftb_kills_all
import Theorems.hex_54.hex_f9.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_coker__f4ab49d364f9
import Theorems.hex_e1.hex_cf.Thm_Formalism_MainNotions_LiftingTheory_lifta_exists_d
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_9d.hex_40.Thm_Formalism_MainNotions_LiftingTheory_lifta_inv_of_q
import Theorems.hex_0f.hex_18.Thm_Formalism_MainNotions_LiftingTheory_lifta_Qq
import Theorems.hex_76.hex_ac.Thm_Formalism_MainNotions_LiftingTheory_lifta_good_of
import Theorems.hex_25.hex_92.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta____X_7066e1baacf0
import Theorems.hex_c2.hex_e1.Thm_Formalism_MainNotions_LiftingTheory_lifta_lifts
import Theorems.hex_92.hex_e5.Thm_Formalism_MainNotions_LiftingTheory_lifta_jumpSet_mono
import Theorems.hex_2f.hex_2f.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_mem_Z1D__35f357a5c68d
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1c.hex_f2.Thm_Formalism_MainNotions_LiftingTheory_finrank_eq_one_case_A
import Theorems.hex_c5.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_gammaD_semilinear
import Theorems.hex_27.hex_96.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_ring_and_module_clauses
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_3a.hex_59.Thm_P2M_Formalism_MainNotions_LiftingTheory_invariant_smul_mem_invariants__b63d35cf2682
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA
attribute [local instance] lifta_towZ
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hp : PD.p = ℓ) (u : ℤ_[ℓ]ˣ)
    (hu : algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ]) = ((W.χΓ W.gam : Oˣ) : O))
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = W.s)
    (h2 : Formalism.MainNotions.DeltaInvariantLattices.P2W W) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h6 : Formalism.MainNotions.DeltaInvariantLattices.WachSaturationExactness W)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (h2b : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexSecondProperty W) (h2c : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexThirdProperty W)
    (h2d : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexFourthProperty W) (hExtC : coreExtΔ W) (hD : coreDss W)
    (hNat : W.s = 1 → PD.p ≠ 2 → W.ClKNat) (hRes : Formalism.MainNotions.CrystallineLiftingBounds.coreResK W)
    (hJmp : Formalism.MainNotions.CrystallineLiftingBounds.coreJumps PD LL O) (hWA : coreWA W)
    (hKer : liftb_HKer W) (hExact : liftb_HExact W) (hStr : lifta_HStr W) (hExt : liftb_HExt W)
    (hOne : liftb_HOne W) : coreLiftA W := by
  have := liftb_neZero W
  intro hA T₁ T₂ F Mi hi hS hJ1
  have hs : W.s = 1 := hA.2.1
  have hp2 : PD.p ≠ 2 := hA.2.2
  rw [hs] at hv
  obtain ⟨c1, c2, hOnto⟩ := hS
  obtain ⟨T₀, ι, hses, c0⟩ := hKer T₁ T₂ F ⟨c1, c2, hOnto⟩
  have hJ := hJmp T₀ T₁ T₂ ι F hses c0 c1 c2
  have hJ0 : JumpsLet W T₀ Mi hi := fun i τ hτ a ha => hJ1 i τ hτ a ((hJ τ a).2 (Or.inl ha))
  have hJ2 : JumpsLet W T₂ Mi hi := fun i τ hτ a ha => hJ1 i τ hτ a ((hJ τ a).2 (Or.inr ha))
  have hc0 := h2c T₀ Mi hi c0 (liftb_jl W T₀ Mi hi hJ0)
  have hc1 := h2c T₁ Mi hi c1 (liftb_jl W T₁ Mi hi hJ1)
  have hd := h2d T₀ T₁ T₂ ι F Mi hi c0 c1 c2 (liftb_jl W T₁ Mi hi hJ1)
  rw [liftb_mx_eq] at hc0 hc1 hd
  have hQ := hc0.1
  have gb₀ := liftb_good_of W T₀ c0 Mi hi (h2 T₀ c0) (h5 T₀ Mi hi c0 (liftb_jl W T₀ Mi hi hJ0)) hQ
  have gb₁ := liftb_good_of W T₁ c1 Mi hi (h2 T₁ c1) (h5 T₁ Mi hi c1 (liftb_jl W T₁ Mi hi hJ1)) hQ
  have gb₂ := liftb_good_of W T₂ c2 Mi hi (h2 T₂ c2) (h5 T₂ Mi hi c2 (liftb_jl W T₂ Mi hi hJ2)) hQ
  have h90 := uniformizer_ring_and_module_clauses W h9 hA T₀ c0
  have R := lifta_ring_of W h90.1
  have g₀ := lifta_good_of W R hs T₀ _ gb₀ h90.2
  have g₁ := lifta_good_of W R hs T₁ _ gb₁ (uniformizer_ring_and_module_clauses W h9 hA T₁ c1).2
  have g₂ := lifta_good_of W R hs T₂ _ gb₂ (uniformizer_ring_and_module_clauses W h9 hA T₂ c2).2
  have hcard : W.DelF.card = PD.p - 1 := by
    rw [(h9 T₀ c0 hs hp2).1, finrank_eq_one_case_A W hA, Nat.div_one]
  obtain ⟨d, hd1⟩ := lifta_exists_d W hp hcard
  have hE := hExact T₀ T₁ T₂ ι F hses
  have hsat := (h6.2.2 T₀ T₁ T₂ ι F c0 c1 c2 hses).2.2.2.1
  have hCKN : ∀ y ∈ W.N T₂, ∃ x ∈ W.N T₁,
      W.map F x = (PD.p ^ (eWA PD.p (Hmax n Mi hi)) : ℕ) • y := by
    intro y hy
    obtain ⟨x, hx, hxe⟩ := liftb_kills_all W F _ (hWA hA T₁ T₂ F Mi hi ⟨c1, c2, hOnto⟩ hJ1) y hy
    exact ⟨x, hx, by rw [hxe, lp, liftb_ns]⟩
  have hL := lifta_lifts W hp hA u hu hv h90.1 ι F Mi hi g₀ g₁ g₂ hE hsat
    (eWA PD.p (Hmax n Mi hi)) hses hd d hd1 h90.2 (lifta_cokerΔ W F d hd1 _ hCKN) c0 hJ0 hD
    (jumpSet W T₁ (Mmax n Mi) (Mmax n hi))
    (lifta_jumpSet_mono W T₀ T₁ _ _ (fun τ a ha => (hJ τ a).2 (Or.inl ha))) (hStr hA T₀ c0) (h6.1 T₀ c0)
  apply liftb_LiftF_of PD F
  intro κ hκ
  obtain ⟨c, hc, hcf, rfl⟩ := (liftb_mem_H1fT PD T₂ κ).1 hκ
  obtain ⟨Tp, ι', π', cp, hext⟩ := hExt T₂ c c2 hcf
  obtain ⟨cone, hone0, e, he, hspan, hφe, hγe⟩ := hOne
  have hJp' := hJmp T₂ Tp W.one ι' π' hext.1 c2 cp cone
  have hJp : JumpsLet W Tp Mi hi := by
    intro i τ hτ a ha
    rcases (hJp' τ a).1 ha with h | h
    · exact hJ2 i τ hτ a h
    · rw [hone0 τ a h]
      exact ⟨by simp, by simp⟩
  have hImg : InImgA W π' (eWA PD.p (Hmax n Mi hi)) := by
    obtain ⟨x, hx, hxe⟩ := liftb_kills_all W π' _
      (hWA hA Tp W.one π' Mi hi ⟨cp, cone, hext.1.2.2.1⟩ hJp) e he
    exact ⟨e, he, hspan, hφe, hγe, x, hx, by rw [hxe, lp, liftb_ns, liftb_ns]⟩
  obtain ⟨y, z, h, hy, hz, hcl⟩ := hExtC hA T₂ Tp ι' π' Mi hi c2 cp hJ2 c hc hext _ hImg
  have hΔ := ((lifta_mem_Z1DΔ W T₂ y z).1 h).2
  have hyΔ : qp W ^ (Mmax n Mi) • y ∈ W.NΔ T₂ := ⟨hy, fun δ hδ => by
    rw [gammaD_semilinear, (W.AΔ.pow_mem (lifta_qΔ W R.πΔ) _) δ hδ, (hΔ δ hδ).1]⟩
  obtain ⟨y₁, z₁, hy₁, ⟨m₁, hm₁, hz₁⟩, h₁, e1, e2⟩ :=
    hL y z hyΔ hz (Formalism.MainNotions.CrystallineLiftingBounds.invariant_cocycle_le_gamma_cocycle W hs hp2 T₂ h)
  have hy₁Δ := lifta_inv_of_q W R T₁ _ y₁ hy₁.2
  have hz₁Δ : ∀ δ ∈ W.DelF, W.γD T₁ δ z₁ = z₁ := by
    rw [hz₁]
    exact (invariant_smul_mem_invariants' W T₁ W.π₀ R.πΔ m₁ hm₁).2
  have h₁Δ : (y₁, z₁) ∈ W.wachCocyclesDelta T₁ := by
    refine (lifta_mem_Z1DΔ W T₁ y₁ z₁).2 ⟨?_, fun δ hδ => ⟨hy₁Δ δ hδ, hz₁Δ δ hδ⟩⟩
    rw [W.gamK_eq_one hs hp2]
    exact h₁
  obtain ⟨m₁X, hm₁X, hm₁Xe⟩ := lifta_π₀_X W R hs T₁ m₁ hm₁.1
  have hf₁ := (hc1.2 y₁ z₁ ((lifta_Qq W R hs T₁ _ y₁).2 hy₁.1)
    ⟨m₁X, hm₁X, by rw [hz₁]; exact hm₁Xe⟩ h₁).1
  refine ⟨W.clK T₁ ⟨(y₁, z₁), h₁Δ⟩, (h2b T₁ c1 _).2 ?_, ?_⟩
  · have hr := hRes hs hp2 T₁ ⟨(y₁, z₁), h₁Δ⟩
    exact hr.symm ▸ hf₁
  have hN := hNat hs hp2 F ⟨(y₁, z₁), h₁Δ⟩
    ((PD.p ^ (eWA PD.p (Hmax n Mi hi) + eUA PD.p (Mmax n Mi)
      (JSet (jumpSet W T₁ (Mmax n Mi) (Mmax n hi)) (Mmax n Mi))) : ℕ) •
        (⟨(y, z), h⟩ : ↥(W.wachCocyclesDelta T₂)))
    (by
      rw [e1, e2]
      rfl)
  refine Eq.trans hN ?_
  refine Eq.trans (map_nsmul (W.clK T₂) _ _) ?_
  refine Eq.trans (congrArg _ hcl) ?_
  rw [← liftb_ns (R := O), smul_smul, ← pow_add]
  congr 2
  simp only [ePA]
  ring
end Formalism.MainNotions.LiftingTheory
