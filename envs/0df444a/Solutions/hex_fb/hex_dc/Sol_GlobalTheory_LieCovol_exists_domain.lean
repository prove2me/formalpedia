-- Prove2me | solution 1 for GlobalTheory.LieCovol.exists_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:49:03.022985+00:00
-- url     : https://prove2.me/submissions/a3a5d4ad-a469-47d2-ba9c-ff5cec58dee5

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
import Theorems.hex_6e.hex_ef.Thm_GlobalTheory_LieCovol_exists_transport
import Theorems.hex_a6.hex_0b.Thm_GlobalTheory_LieCovol_exists_act
import Theorems.hex_ff.hex_96.Thm_GlobalTheory_LieCovol_vInv_pow_le
import Theorems.hex_00.hex_57.Thm_GlobalTheory_LieCovol_covolume_eq_relIndex_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f8.hex_a8.Thm_GlobalTheory_LatFacts_intB_apply
import Theorems.hex_f1.hex_31.Thm_GlobalTheory_LatFacts_volume_fd_intB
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
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GlobalTheory.LieCovol
private theorem mem_span_ratB_iff_forall_mem_range (K : Type) [Field K] [NumberField K] (j : ℕ) (z : Fin j → K) :
    z ∈ Submodule.span ℤ (Set.range (GlobalTheory.LatFacts.ratB K j)) ↔ ∀ a, z a ∈ (algebraMap (𝓞 K) K).range := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, i⟩, rfl⟩ := hx
      intro b
      simp only [GlobalTheory.LatFacts.ratB, Pi.basis_apply]
      by_cases hb : b = a
      · subst hb
        simp [NumberField.integralBasis_apply]
      · simp [Pi.single_eq_of_ne hb]
    | zero => intro b; exact ⟨0, by simp⟩
    | add x y _ _ hx hy => intro b; simpa using add_mem (hx b) (hy b)
    | smul n x _ hx => intro b; simpa using zsmul_mem (hx b) n
  · intro hz
    rw [← Finset.univ_sum_single z]
    refine Submodule.sum_mem _ fun a _ => ?_
    have h1 : z a ∈ Submodule.span ℤ (Set.range (NumberField.integralBasis K)) :=
      (NumberField.mem_span_integralBasis K).2 (hz a)
    have h2 := Submodule.mem_map_of_mem (f := LinearMap.single ℤ (fun _ : Fin j => K) a) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨a, i⟩, by simp [GlobalTheory.LatFacts.ratB, Pi.basis_apply]⟩
private theorem mem_span_intB_iff_exists_emb (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (j : ℕ)
    (y : GlobalTheory.FlagBase.VecInf K j) :
    y ∈ Submodule.span ℤ (Set.range (GlobalTheory.LatFacts.intB K j)) ↔
      ∃ x : Fin j → 𝓞 K, GlobalTheory.LatFacts.emb K j (fun a => (x a : K)) = y := by
  have hr : Set.range (GlobalTheory.LatFacts.intB K j) =
      (GlobalTheory.LatFacts.emb K j).toIntLinearMap '' Set.range (GlobalTheory.LatFacts.ratB K j) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact GlobalTheory.LatFacts.intB_apply K j i
  rw [hr, ← Submodule.map_span, Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_span_ratB_iff_forall_mem_range] at hz
    choose x hx using hz
    refine ⟨x, ?_⟩
    show GlobalTheory.LatFacts.emb K j _ = GlobalTheory.LatFacts.emb K j z
    congr 1
    funext a
    exact hx a
  · rintro ⟨x, rfl⟩
    exact ⟨fun a => (x a : K), (mem_span_ratB_iff_forall_mem_range K j _).2 fun a => ⟨x a, rfl⟩, rfl⟩
variable {K : Type} [Field K] {N : ℕ}
section Cell
variable {Z U : Matrix (Fin N) (Fin N) K} {R : Finset (Fin N × Fin N)}
end Cell
end GlobalTheory.LieCovol
end
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
namespace GlobalTheory.LieCovol
theorem _root_.solution (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (ι : Type) [Fintype ι]
    (τ : ι → (K →+* ℂ)) (hτ : ∀ w : InfinitePlace K, ∃! v, InfinitePlace.mk (τ v) = w) (R : Type) [Fintype R] [DecidableEq R]
    (H : AddSubgroup (R → 𝓞 K)) (hH : H.index ≠ 0) (M : ι → Matrix R R ℂ) (hM : ∀ v, (M v).det = 1)
    (Λ : Submodule ℤ (ι → R → ℂ))
    (hΛ : ∀ c, c ∈ Λ ↔ ∃ x ∈ H, ∀ v, M v *ᵥ c v = fun q => τ v (x q)) :
    ∃ Ω : Set (ι → R → ℂ), MeasurableSet Ω ∧ IsAddFundamentalDomain Λ Ω volume ∧
      volume Ω ≤ ENNReal.ofReal (H.index * (|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ Fintype.card R) := by
  classical
  have : (MeasureTheory.volume : MeasureTheory.Measure (GlobalTheory.FlagBase.VecInf K (Fintype.card R))).IsAddHaarMeasure :=
    MeasureTheory.Measure.pi.isAddHaarMeasure _
  have : (MeasureTheory.volume : MeasureTheory.Measure (ι → R → ℂ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.pi.isAddHaarMeasure _
  set j := Fintype.card R with hj
  let r : R ≃ Fin j := Fintype.equivFin R
  obtain ⟨Ψ, hΨ, hΨe⟩ := exists_transport K ι τ hτ R j r
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_act ι R M hM
  let T : (ι → R → ℂ) ≃L[ℝ] GlobalTheory.FlagBase.VecInf K j := Φ.trans Ψ
  have hT : MeasurePreserving T volume volume := hΨ.comp hΦ
  let g0 : (R → 𝓞 K) →+ (Fin j → K) :=
    { toFun := fun x a => ((x (r.symm a) : 𝓞 K) : K)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let f0 : (R → 𝓞 K) →+ GlobalTheory.FlagBase.VecInf K j := (GlobalTheory.LatFacts.emb K j).comp g0
  have hf0 : ∀ x, f0 x = GlobalTheory.LatFacts.emb K j (fun a => ((x (r.symm a) : 𝓞 K) : K)) := fun x => rfl
  have hf0inj : Function.Injective f0 := by
    intro x y hxy
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    funext q
    have h1 := congrFun (congrFun hxy w) (r q)
    simp only [hf0, GlobalTheory.LatFacts.emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply] at h1
    exact Subtype.val_injective (w.embedding.injective h1)
  let Lf : Submodule ℤ (GlobalTheory.FlagBase.VecInf K j) := Submodule.span ℤ (Set.range (GlobalTheory.LatFacts.intB K j))
  let LH : Submodule ℤ (GlobalTheory.FlagBase.VecInf K j) := AddSubgroup.toIntSubmodule (H.map f0)
  have hLH : ∀ y, y ∈ LH ↔ ∃ x ∈ H, f0 x = y := fun y => AddSubgroup.mem_map
  have hLf : Lf.toAddSubgroup = (⊤ : AddSubgroup (R → 𝓞 K)).map f0 := by
    ext y
    simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and]
    rw [mem_span_intB_iff_exists_emb]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun q => x (r q), by rw [hf0]; simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun a => x (r.symm a), rfl⟩
  have hle : LH ≤ Lf := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := (hLH y).1 hy
    have h2 : f0 x ∈ Lf.toAddSubgroup := by
      rw [hLf]
      exact AddSubgroup.mem_map_of_mem _ (AddSubgroup.mem_top x)
    exact h2
  have hidx : LH.toAddSubgroup.relIndex Lf.toAddSubgroup = H.index := by
    rw [hLf, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.relIndex_map_map_of_injective _ _ hf0inj,
      AddSubgroup.relIndex_top_right]
  have hdLf : DiscreteTopology Lf := by
    dsimp only [Lf]
    infer_instance
  have : IsZLattice ℝ Lf := by
    dsimp only [Lf]
    infer_instance
  have : DiscreteTopology LH := DiscreteTopology.of_subset (s := (Lf : Set _)) hdLf hle
  have : IsZLattice ℝ LH := by
    refine ⟨eq_top_iff.2 ?_⟩
    rw [← IsZLattice.span_top (K := ℝ) (L := Lf), Submodule.span_le]
    intro y hy
    have hmem : (LH.toAddSubgroup.relIndex Lf.toAddSubgroup) • y ∈ LH.toAddSubgroup :=
      AddSubgroup.nsmul_relIndex_mem _ hy
    rw [hidx] at hmem
    have hn : (H.index : ℝ) ≠ 0 := by exact_mod_cast hH
    have hy' : y = (H.index : ℝ)⁻¹ • ((H.index : ℝ) • y) := by
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    rw [hy']
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Nat.cast_smul_eq_nsmul]
    exact hmem
  have hΛeq : Λ = ZLattice.comap ℝ LH T.toLinearMap := by
    ext c
    rw [hΛ]
    show _ ↔ T c ∈ LH
    rw [hLH]
    have hTc : T c = Ψ (fun v => M v *ᵥ c v) := by
      show Ψ (Φ c) = _
      congr 1
      funext v
      exact hΦe c v
    rw [hTc]
    constructor
    · rintro ⟨x, hx, hxe⟩
      refine ⟨x, hx, ?_⟩
      have e1 := hΨe (fun q => ((x q : 𝓞 K) : K))
      rw [hf0, ← e1]
      congr 1
      funext v
      exact (hxe v).symm
    · rintro ⟨x, hx, hxe⟩
      refine ⟨x, hx, fun v => ?_⟩
      have e1 := hΨe (fun q => ((x q : 𝓞 K) : K))
      rw [hf0, ← e1] at hxe
      exact (congrFun (Ψ.injective hxe) v).symm
  subst hΛeq
  let b := Module.Free.chooseBasis ℤ (ZLattice.comap ℝ LH T.toLinearMap)
  refine ⟨ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), ZSpan.fundamentalDomain_measurableSet _,
    ZLattice.isAddFundamentalDomain b volume, ?_⟩
  have hfin : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hcovLf : ZLattice.covolume Lf volume = Formalism.HermitianLatticesTheory.vInv K ^ (Formalism.HermitianLatticesTheory.fDeg K * j) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Lf volume
      (ZSpan.isAddFundamentalDomain (GlobalTheory.LatFacts.intB K j) volume)]
    exact GlobalTheory.LatFacts.volume_fd_intB K j
  rw [← ofReal_measureReal hfin, ← ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZLattice.isAddFundamentalDomain b volume), ZLattice.covolume_comap LH volume volume hT,
    covolume_eq_relIndex_mul volume LH Lf hle, hidx, hcovLf]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by unfold Formalism.HermitianLatticesTheory.vInv; positivity) (vInv_pow_le K) _
end GlobalTheory.LieCovol
