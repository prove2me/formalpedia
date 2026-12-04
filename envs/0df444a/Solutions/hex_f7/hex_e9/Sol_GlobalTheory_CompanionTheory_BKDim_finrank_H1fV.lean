-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BKDim.finrank_H1fV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:33.644688+00:00
-- url     : https://prove2.me/submissions/1b900041-ef99-482f-9aa8-2dba305e8331

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_b6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SurjectiveHalf
import Definitions.hex_5e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTmulOneOfFrobFixedOfMemFilZero
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f2.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExact
import Theorems.hex_b4.hex_fe.Thm_GlobalTheory_CompanionTheory_BKDim_finite_of_map_of_ker
import Theorems.hex_43.hex_10.Thm_GlobalTheory_CompanionTheory_BKDim_finrank_map_add
import Theorems.hex_ee.hex_fd.Thm_P2M_GlobalTheory_CompanionTheory_BKDim_tmul_one_injective__10c0a535545d
import Theorems.hex_26.hex_ce.Thm_GlobalTheory_CompanionTheory_BKDim_mem_Dcris
import Theorems.hex_bd.hex_5d.Thm_GlobalTheory_CompanionTheory_BKDim_mem_DdR
import Theorems.hex_09.hex_85.Thm_P2M_GlobalTheory_CompanionTheory_BKDim__V_actVB_70c05f2f068d
import Theorems.hex_44.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_BKDim__VB_actVB_c8ebd820ef42
import Theorems.hex_bf.hex_b2.Thm_GlobalTheory_CompanionTheory_BKDim_ker_cob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_97.hex_73.Thm_GlobalTheory_DRFil_mem_Dcris
import Theorems.hex_53.hex_47.Thm_GlobalTheory_DRFil_mem_DdR
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_1a.hex_a5.Thm_GlobalTheory_JumpDescent_mem_DdR
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace G] [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
namespace GlobalTheory.CompanionTheory.BKDim
theorem _root_.solution [Module.Finite LL V] [Module.Finite LL ↥(Dcris PD ρ)]
    [Module.Finite LL ↥(DdR PD ρ)] (hc : ∀ v, Continuous fun g => ρ g v - v)
    (hk : ∀ x : V ⊗[Qp] B, φVB PD (LL := LL) (V := V) x = x →
      ιV PD (LL := LL) (V := V) x ∈ FilV PD (LL := LL) (V := V) 0 → ∃ v : V, x = v ⊗ₜ[Qp] (1 : B))
    (hd : ∀ d₁ ∈ Dcris PD ρ, ∀ d₂ ∈ DdR PD ρ, ∃ (x : V ⊗[Qp] B) (y : V ⊗[Qp] BdR) (c : G → V),
      y ∈ FilV PD (LL := LL) (V := V) 0 ∧ x - φVB PD (LL := LL) (V := V) x = d₁ ∧
      ιV PD (LL := LL) (V := V) x - y = d₂ ∧ c ∈ finiteCocycles PD ρ ∧
      ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x)
    (hl : ∀ (c : G → V) (x : V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) →
      ∃ d ∈ DdR PD ρ, ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0) :
    (finrank LL (FiniteCohomology PD ρ) : ℤ) = finrank LL ↥(H0V ρ) +
      ((finrank LL ↥(DdR PD ρ) : ℤ) - finrank LL ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0)) := by
  let β : ((G → V) × (V ⊗[Qp] B) × (V ⊗[Qp] BdR)) →ₗ[LL] (V ⊗[Qp] B) × (V ⊗[Qp] BdR) :=
    (((LinearMap.id - φVB PD (LL := LL) (V := V)) ∘ₗ LinearMap.fst LL _ _).prod
      (ιV PD (LL := LL) (V := V) ∘ₗ LinearMap.fst LL _ _ - LinearMap.snd LL _ _)) ∘ₗ
      LinearMap.snd LL _ _
  have hβ : ∀ t, β t = (t.2.1 - φVB PD (LL := LL) (V := V) t.2.1,
      ιV PD (LL := LL) (V := V) t.2.1 - t.2.2) := fun t => rfl
  let j : V →ₗ[LL] V ⊗[Qp] B := (AlgebraTensorModule.mk Qp LL V B).flip 1
  have hj : ∀ v, j v = v ⊗ₜ[Qp] (1 : B) := fun v => rfl
  let α : V →ₗ[LL] ((G → V) × (V ⊗[Qp] B) × (V ⊗[Qp] BdR)) :=
    (cob ρ).prod (j.prod (ιV PD (LL := LL) (V := V) ∘ₗ j))
  have hα : ∀ v, α v = (fun g => ρ g v - v, v ⊗ₜ[Qp] (1 : B),
      ιV PD (LL := LL) (V := V) (v ⊗ₜ[Qp] (1 : B))) := fun v => rfl
  have hact : ∀ g (v : V), actVB PD ρ g (v ⊗ₜ[Qp] (1 : B)) = ρ g v ⊗ₜ[Qp] (1 : B) := by
    intro g v; simp [actVB]
  have hφ1 : ∀ v : V, φVB PD (LL := LL) (V := V) (v ⊗ₜ[Qp] (1 : B)) = v ⊗ₜ[Qp] (1 : B) := by
    intro v; simp [φVB]
  have hcob : ∀ v : V, cob ρ v ∈ finiteCocycles PD ρ := by
    intro v
    refine ⟨⟨hc v, fun g h => ?_⟩, v ⊗ₜ[Qp] (1 : B), fun g => ?_⟩
    · change ρ (g * h) v - v = (ρ g v - v) + ρ g (ρ h v - v)
      rw [map_mul, Module.End.mul_apply, map_sub]; abel
    · rw [hact, ← sub_tmul]; rfl
  have e1 : (Triples PD ρ).map β = (Dcris PD ρ).prod (DdR PD ρ) := by
    apply le_antisymm
    · rintro _ ⟨t, ⟨-, h2, -, h4⟩, rfl⟩
      rw [hβ]
      refine ⟨(mem_Dcris PD ρ).2 fun g => ?_, h4⟩
      have h5 := hφ1 (t.1 g)
      rw [h2, map_sub, φVB_actVB] at h5
      change actVB PD ρ g (_ - _) = _ - _
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub, h5]
    · rintro ⟨d₁, d₂⟩ ⟨h1, h2⟩
      obtain ⟨x, y, c, k1, k2, k3, k4, k5⟩ := hd d₁ h1 d₂ h2
      refine ⟨(c, x, y), ⟨k4, k5, k1, ?_⟩, ?_⟩
      · change ιV PD (LL := LL) (V := V) x - y ∈ _
        rw [k3]; exact h2
      · rw [hβ, ← k2, ← k3]
  have e2 : Triples PD ρ ⊓ LinearMap.ker β = LinearMap.range α := by
    apply le_antisymm
    · rintro ⟨c, x, y⟩ ⟨⟨-, h2, h3, -⟩, h5⟩
      have h6 : β (c, x, y) = 0 := h5
      rw [hβ, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero] at h6
      obtain ⟨h6, h7⟩ := h6
      dsimp only at h2 h3 h6 h7
      obtain ⟨v, rfl⟩ := hk x h6.symm (h7 ▸ h3)
      refine ⟨v, ?_⟩
      rw [hα, h7]
      congr 1
      funext g
      apply tmul_one_injective' PD
      rw [h2, hact, sub_tmul]
    · rintro _ ⟨v, rfl⟩
      refine ⟨⟨hcob v, fun g => ?_, ?_, ?_⟩, ?_⟩
      · rw [hα]
        dsimp only
        rw [hact, sub_tmul]
      · refine ⟨v ⊗ₜ ⟨1, PD.one_mem⟩, ?_⟩
        rw [hα]
        simp [ιV]
      · rw [hα]
        simp
      · change β (α v) = 0
        rw [hβ, hα]
        simp [hφ1]
  have hαi : Function.Injective α := by
    intro v w h
    rw [hα, hα] at h
    exact tmul_one_injective' PD (congrArg (fun t => t.2.1) h)
  have e3 : (Triples PD ρ).map (LinearMap.fst LL _ _) = finiteCocycles PD ρ := by
    apply le_antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.1
    · intro c hc'
      obtain ⟨x, hx⟩ := hc'.2
      obtain ⟨d, h1, h2⟩ := hl c x hx
      refine ⟨(c, x, ιV PD (LL := LL) (V := V) x - d), ⟨hc', hx, h2, ?_⟩, rfl⟩
      simpa using h1
  have e4 : Triples PD ρ ⊓ LinearMap.ker (LinearMap.fst LL _ _) =
      ((Dcris PD ρ).prod (DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0)).map (LinearMap.inr LL _ _) := by
    have hι : ∀ x ∈ Dcris PD ρ, ιV PD (LL := LL) (V := V) x ∈ DdR PD ρ := fun x hx =>
      (mem_DdR PD ρ).2 fun g => by rw [← ιV_actVB, (mem_Dcris PD ρ).1 hx g]
    apply le_antisymm
    · rintro ⟨c, x, y⟩ ⟨⟨-, h2, h3, h4⟩, h5⟩
      have h6 : c = 0 := h5
      subst h6
      have hx : x ∈ Dcris PD ρ := (mem_Dcris PD ρ).2 fun g => by
        have := h2 g
        simp only [Pi.zero_apply, zero_tmul] at this
        exact sub_eq_zero.1 this.symm
      refine ⟨(x, y), ⟨hx, ?_, h3⟩, rfl⟩
      have := Submodule.sub_mem _ (hι x hx) h4
      simpa using this
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hy'⟩, rfl⟩
      refine ⟨⟨Submodule.zero_mem _, fun g => ?_, hy', Submodule.sub_mem _ (hι x hx) hy⟩, rfl⟩
      change (0 : V) ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x
      rw [(mem_Dcris PD ρ).1 hx g, sub_self, zero_tmul]
  haveI : Module.Finite LL ↥((Triples PD ρ).map β) := by
    rw [e1]; exact Module.Finite.equiv (prodEquiv _ _).symm
  haveI : Module.Finite LL ↥(Triples PD ρ ⊓ LinearMap.ker β) := by
    rw [e2]; infer_instance
  haveI : Module.Finite LL ↥(Triples PD ρ) := finite_of_map_of_ker _ β
  haveI : Module.Finite LL ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0) :=
    Submodule.finiteDimensional_of_le inf_le_left
  haveI : Module.Finite LL ↥(finiteCocycles PD ρ) := by
    rw [← e3]; infer_instance
  have d1 := finrank_map_add (Triples PD ρ) β
  rw [e1, e2, (prodEquiv _ _).finrank_eq, Module.finrank_prod,
    LinearMap.finrank_range_of_inj hαi] at d1
  have d2 := finrank_map_add (Triples PD ρ) (LinearMap.fst LL _ _)
  rw [e3, e4, ← (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq,
    (prodEquiv _ _).finrank_eq, Module.finrank_prod] at d2
  have d3 := Submodule.finrank_quotient_add_finrank ((B1 ρ).comap (finiteCocycles PD ρ).subtype)
  have hle : B1 ρ ≤ finiteCocycles PD ρ := by
    rintro _ ⟨v, rfl⟩; exact hcob v
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at d3
  have d4 := LinearMap.finrank_range_add_finrank_ker (cob ρ)
  rw [ker_cob] at d4
  change finrank LL ↥(B1 ρ) + _ = _ at d4
  change finrank LL (FiniteCohomology PD ρ) + _ = _ at d3
  omega
end GlobalTheory.CompanionTheory.BKDim
