-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:06:17.04723+00:00
-- url     : https://prove2.me/submissions/d6838d77-d541-41fa-ab2b-5039e998908e

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_a8.hex_d5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_evaluation_eq_homomorphism
import Theorems.hex_17.hex_39.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_isBas_letter
import Theorems.hex_ba.hex_c9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_ser_cv
import Theorems.hex_a6.hex_fc.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_ser_sum
import Theorems.hex_fd.hex_bc.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_ser_shift
import Theorems.hex_ac.hex_5d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_levN_sum_smul
import Theorems.hex_88.hex_d0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_lead_F
import Theorems.hex_9c.hex_58.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_lead_F_span
import Theorems.hex_fb.hex_56.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_constantCoeff_det
import Theorems.hex_31.hex_c4.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_order_of_rows
import Theorems.hex_2c.hex_34.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_cancel_rows
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_44.hex_85.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Hodge_mem_of_mem_filC
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
theorem _root_.solution (hR : BT.Ring9 W) (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
    (hζ : IsPrimitiveRoot ζ PD.p) (τ : K →ₐ[Qp] LL) (hιD : Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i = DdRE PD T.ρ τ)
    (hA1 : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ),
      W.levN T i ζ ⟨_, hk⟩ j ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i ∧ (j < k → W.levN T i ζ ⟨_, hk⟩ j = 0))
    (hA2 : Submodule.span LL {w | ∃ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
      w = W.levN T i ζ ⟨_, hk⟩ k} = Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i)
    (h3 : ∀ (x : ↥(W.N T)) (k : ℤ), W.levN T i ζ ((letE i : LetA O n) • x) k ∈
      Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i ⊓ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-k))
    (h4 : ∀ (k : ℤ), ∀ w ∈ FildR PD T.ρ τ (-k), ∃ (x : ↥(W.N T)) (c : LL), c ≠ 0 ∧
      (∀ j < k, c • W.levN T i ζ ((letE i : LetA O n) • x) j ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-j + 1)) ∧
      c • W.levN T i ζ ((letE i : LetA O n) • x) k - w ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-k + 1))
    {R : ℕ} (b : Fin R → W.DD T) (hb : ∀ m, b m ∈ W.NΔ T)
    (huniq : ∀ x ∈ W.N T, ∃! a : Fin R → LetA O n, x = ∑ j, a j • b j)
    (hΔ : ∀ x ∈ W.NΔ T, ∃ a : Fin R → LetA O n, (∀ j, a j ∈ W.AΔ) ∧ x = ∑ j, a j • b j)
    {r : ℕ} (e e' : Fin r → W.DD T) (he : IsBas W T i e) (he' : IsBas W T (i - 1) e') (M : ℕ)
    (P : Matrix (Fin r) (Fin r) (PowerSeries O))
    (hP : ∀ k, Formalism.MainNotions.LiftingTheory.qp W ^ M • W.φD T (e' k) = ∑ m, at0 W (P m k) • e m)
    (bF : Module.Basis (Fin r) LL ↥(DdRE PD T.ρ τ)) (α : Fin r → ℤ) (H : ℤ) (hαH : ∀ ℓ, α ℓ < H)
    (hH : ∀ a, H ≤ a → FildR PD T.ρ τ a = ⊥)
    (hbF : ∀ ℓ, ((bF ℓ : ↥(DdRE PD T.ρ τ)) : T.V ⊗[Qp] BdR) ∈ FildR PD T.ρ τ (α ℓ))
    (hcoord : ∀ a (y : ↥(DdRE PD T.ρ τ)), (y : T.V ⊗[Qp] BdR) ∈ FildR PD T.ρ τ a → ∀ ℓ, α ℓ < a →
      bF.coord ℓ y = 0) :
    ∃ w : ℕ, (levA W hR i ζ P.det).order = w ∧ (w : ℤ) = M * r + ∑ ℓ, α ℓ := by
  classical

  choose κ hκ using fun ℓ => LinearMap.exists_extend (p := DdRE PD T.ρ τ) (bF.coord ℓ)
  have hκD : ∀ ℓ (y : ↥(DdRE PD T.ρ τ)), κ ℓ (y : T.V ⊗[Qp] BdR) = bF.coord ℓ y := fun ℓ y =>
    LinearMap.congr_fun (hκ ℓ) y
  have hFilD : ∀ a, FildR PD T.ρ τ a ≤ DdRE PD T.ρ τ := fun a => inf_le_left
  have hκv : ∀ ℓ a y, y ∈ FildR PD T.ρ τ a → α ℓ < a → κ ℓ y = 0 := by
    intro ℓ a y hy hlt
    rw [show y = ((⟨y, hFilD a hy⟩ : ↥(DdRE PD T.ρ τ)) : T.V ⊗[Qp] BdR) from rfl, hκD]
    exact hcoord a ⟨y, hFilD a hy⟩ hy ℓ hlt
  have hmemF : ∀ a y, y ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i → y ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ a →
      y ∈ FildR PD T.ρ τ a := by
    intro a y hy hf
    rw [hιD] at hy
    exact Formalism.MainNotions.RamifiedCoefficientChains.S9.Hodge.mem_of_mem_filC PD T.ρ τ (FildR PD T.ρ τ a) (hFilD a) hy hf

  set En : Fin r → ℤ → T.V ⊗[Qp] BdR := fun m => W.levN T i ζ ⟨e m, (he.1 m).1⟩ with hEn
  have hEfil : ∀ m j, En m j ∈ FildR PD T.ρ τ (-j) := by
    intro m j
    have h := h3 ⟨e m, (he.1 m).1⟩ j
    have hs : (letE i : LetA O n) • (⟨e m, (he.1 m).1⟩ : ↥(W.N T)) = ⟨e m, (he.1 m).1⟩ :=
      Subtype.ext (he.1 m).2.1
    rw [hs] at h
    exact hmemF _ _ h.1 h.2
  set s₀ : ℕ := H.toNat + M with hs₀
  have hEv : ∀ m, ∀ j < -(s₀ : ℤ), En m j = 0 := by
    intro m j hj
    have := hEfil m j
    rw [hH (-j) (by omega)] at this
    exact (Submodule.mem_bot LL).1 this

  have hmem : ∀ k, Formalism.MainNotions.LiftingTheory.qp W ^ M • W.φD T (e' k) ∈ W.N T := fun k => by
    rw [hP k]
    exact Submodule.sum_mem _ fun m _ => (W.N T).smul_mem _ (he.1 m).1
  set Fn : Fin r → ℤ → T.V ⊗[Qp] BdR := fun k => W.levN T i ζ ⟨_, hmem k⟩ with hFn
  have hlevA : ∀ f, levA W hR i ζ f = W.lev i ζ (at0 W f) := fun f => by
    rw [levA, AlgHom.comp_apply, BT.evaluation_eq_homomorphism W hR]
  have hFrel : ∀ k, Fn k = fun j => ∑ m, cv (levA W hR i ζ (P m k)) (En m) j := by
    intro k
    have hsub : (⟨_, hmem k⟩ : ↥(W.N T)) = ∑ m, (at0 W (P m k)) • (⟨e m, (he.1 m).1⟩ : ↥(W.N T)) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact hP k
    simp only [hFn, hEn]
    rw [hsub, levN_sum_smul]
    simp_rw [hlevA]
  have hFlead := fun k j => lead_F W hR hA T i ζ hζ hA1 e' (fun k => (he'.1 k).1) M hmem k j

  let Em : Matrix (Fin r) (Fin r) (PowerSeries LL) := Matrix.of fun ℓ m => ser (κ ℓ) s₀ (En m)
  let E0 : Matrix (Fin r) (Fin r) (PowerSeries LL) :=
    Matrix.of fun ℓ m => PowerSeries.mk fun j => κ ℓ (En m ((j : ℤ) + -α ℓ))
  have hE : ∀ ℓ m, Em ℓ m = X ^ ((-α ℓ + s₀).toNat) * E0 ℓ m := by
    intro ℓ m
    have := hαH ℓ
    exact ser_shift (κ ℓ) s₀ (En m) (-α ℓ) (by omega)
      (fun j hj => hκv ℓ (-j) _ (hEfil m j) (by omega))
  let Fm : Matrix (Fin r) (Fin r) (PowerSeries LL) := Matrix.of fun ℓ k => ser (κ ℓ) s₀ (Fn k)
  let F0 : Matrix (Fin r) (Fin r) (PowerSeries LL) :=
    Matrix.of fun ℓ k => PowerSeries.mk fun j => κ ℓ (Fn k ((j : ℤ) + M))
  have hF : ∀ ℓ k, Fm ℓ k = X ^ (((M : ℤ) + s₀).toNat) * F0 ℓ k := by
    intro ℓ k
    exact ser_shift (κ ℓ) s₀ (Fn k) M (by omega)
      (fun j hj => by rw [show Fn k j = 0 from (hFlead k j).1 hj, map_zero])
  let Pl : Matrix (Fin r) (Fin r) (PowerSeries LL) := P.map (levA W hR i ζ)
  have hmul : Fm = Em * Pl := by
    refine Matrix.ext fun ℓ k => ?_
    simp only [Fm, Em, Pl, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
    rw [hFrel k, ser_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ser_cv (κ ℓ) s₀ _ _ (hEv m), mul_comm]

  have hF0 : constantCoeff F0.det ≠ 0 := by
    rw [constantCoeff_det]
    have hvD : ∀ k, Fn k M ∈ DdRE PD T.ρ τ := fun k => by rw [← hιD]; exact (hFlead k M).2
    let vv : Fin r → ↥(DdRE PD T.ρ τ) := fun k => ⟨Fn k M, hvD k⟩
    have hspan : ⊤ ≤ Submodule.span LL (Set.range vv) := by
      intro y _
      have hy : (y : T.V ⊗[Qp] BdR) ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i := by rw [hιD]; exact y.2
      have h1 := lead_F_span W hR hA T i ζ hζ hA1 hA2 b hb huniq hΔ e' he' M hmem hy
      have h2 : Set.range (fun k => W.levN T i ζ ⟨_, hmem k⟩ M) = (DdRE PD T.ρ τ).subtype '' Set.range vv := by
        rw [← Set.range_comp]; rfl
      rw [h2, ← Submodule.map_span] at h1
      obtain ⟨y', hy', hyy⟩ := h1
      rwa [← Subtype.ext hyy]
    have hli : LinearIndependent LL vv :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspan
        (by rw [Fintype.card_fin, Module.finrank_eq_card_basis bF, Fintype.card_fin])
    let Bv : Module.Basis (Fin r) LL ↥(DdRE PD T.ρ τ) := Module.Basis.mk hli hspan
    have hmat : F0.map constantCoeff = bF.toMatrix Bv := by
      refine Matrix.ext fun ℓ k => ?_
      simp only [F0, Matrix.map_apply, Matrix.of_apply, Module.Basis.toMatrix_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Bv, Module.Basis.mk_apply]
      rw [← Module.Basis.coord_apply, ← hκD]
      simp [vv]
    rw [hmat]
    intro h0
    have := congrArg Matrix.det (Module.Basis.toMatrix_mul_toMatrix_flip bF Bv)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this

  have hE0 : constantCoeff E0.det ≠ 0 := by
    choose xs cs hcs hlow hdiag using fun ℓ => h4 (-α ℓ) (bF ℓ) (by rw [neg_neg]; exact hbF ℓ)
    have hb'i := BT.isBas_letter W hR T b hb huniq hΔ i
    choose Hc hHc using fun j => (he.2 _ (hb'i.1 j).1 (hb'i.1 j).2).exists
    choose aa haa using fun ℓ => (huniq _ (xs ℓ).2).exists
    let β : Fin r → Fin r → LetA O n := fun m ℓ => ∑ j, aa ℓ j * at0 W (Hc j m)
    set Xn : Fin r → ℤ → T.V ⊗[Qp] BdR := fun ℓ => W.levN T i ζ ((letE i : LetA O n) • xs ℓ) with hXn
    have hXrel : ∀ ℓ, Xn ℓ = fun j => ∑ m, cv (W.lev i ζ (β m ℓ)) (En m) j := by
      intro ℓ
      have hsub : (letE i : LetA O n) • xs ℓ = ∑ m, β m ℓ • (⟨e m, (he.1 m).1⟩ : ↥(W.N T)) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [haa ℓ, Finset.smul_sum]
        simp_rw [smul_comm (letE i : LetA O n), hHc, Finset.smul_sum, smul_smul, β, Finset.sum_smul]
        rw [Finset.sum_comm]
      simp only [hXn]
      rw [hsub, levN_sum_smul]
    have hXfil : ∀ ℓ j, Xn ℓ j ∈ FildR PD T.ρ τ (-j) := fun ℓ j =>
      hmemF _ _ (h3 (xs ℓ) j).1 (h3 (xs ℓ) j).2
    let Xm : Matrix (Fin r) (Fin r) (PowerSeries LL) := Matrix.of fun ℓ' ℓ => ser (κ ℓ') s₀ (Xn ℓ)
    let X0 : Matrix (Fin r) (Fin r) (PowerSeries LL) :=
      Matrix.of fun ℓ' ℓ => PowerSeries.mk fun j => κ ℓ' (Xn ℓ ((j : ℤ) + -α ℓ'))
    let Bl : Matrix (Fin r) (Fin r) (PowerSeries LL) := Matrix.of fun m ℓ => W.lev i ζ (β m ℓ)
    have hX : ∀ ℓ' ℓ, Xm ℓ' ℓ = X ^ ((-α ℓ' + s₀).toNat) * X0 ℓ' ℓ := by
      intro ℓ' ℓ
      have := hαH ℓ'
      exact ser_shift (κ ℓ') s₀ (Xn ℓ) (-α ℓ') (by omega)
        (fun j hj => hκv ℓ' (-j) _ (hXfil ℓ j) (by omega))
    have hXmul : Xm = Em * Bl := by
      refine Matrix.ext fun ℓ' ℓ => ?_
      simp only [Xm, Em, Bl, Matrix.of_apply, Matrix.mul_apply]
      rw [hXrel ℓ, ser_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ser_cv (κ ℓ') s₀ _ _ (hEv m), mul_comm]
    have hX0 : constantCoeff X0.det ≠ 0 := by
      rw [constantCoeff_det]
      set C0 := X0.map constantCoeff with hC0
      have hC0e : ∀ ℓ' ℓ, C0 ℓ' ℓ = κ ℓ' (Xn ℓ (-α ℓ')) := by
        intro ℓ' ℓ
        simp [hC0, X0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      let M' : Matrix (Fin r) (Fin r) LL := Matrix.of fun ℓ' ℓ => cs ℓ * C0 ℓ' ℓ
      have hM'e : ∀ ℓ' ℓ, M' ℓ' ℓ = κ ℓ' (cs ℓ • Xn ℓ (-α ℓ')) := by
        intro ℓ' ℓ
        simp only [M', Matrix.of_apply, hC0e, map_smul, smul_eq_mul]
      have hBT : M'.BlockTriangular α := by
        intro ℓ' ℓ hlt
        rw [hM'e]
        have hin : cs ℓ • Xn ℓ (-α ℓ') ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i :=
          Submodule.smul_mem _ _ (h3 (xs ℓ) (-α ℓ')).1
        have hlo := hlow ℓ (-α ℓ') (by omega)
        have hf := hmemF _ _ hin hlo
        exact hκv ℓ' _ _ hf (by omega)
      have hblock : ∀ a, M'.toSquareBlock α a = 1 := by
        intro a
        refine Matrix.ext fun ⟨ℓ', h'⟩ ⟨ℓ, h⟩ => ?_
        simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
        rw [hM'e]
        have hαe : α ℓ' = α ℓ := h'.trans h.symm
        rw [hαe]
        have hin : cs ℓ • Xn ℓ (-α ℓ) - (bF ℓ : T.V ⊗[Qp] BdR) ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i := by
          refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (h3 (xs ℓ) (-α ℓ)).1) ?_
          rw [hιD]; exact (bF ℓ).2
        have hf := hmemF _ _ hin (hdiag ℓ)
        have h0 := hκv ℓ' _ _ hf (by omega)
        rw [map_sub, sub_eq_zero] at h0
        rw [h0, hκD, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
          Matrix.one_apply]
        by_cases hll : ℓ = ℓ'
        · subst hll; simp
        · rw [if_neg hll, if_neg]
          intro hq
          exact hll (congrArg Subtype.val hq).symm
      have hdetM : M'.det = 1 := by
        rw [hBT.det]
        simp [hblock]
      have hdetM' : M'.det = (∏ ℓ, cs ℓ) * C0.det := Matrix.det_mul_row cs C0
      rw [hdetM'] at hdetM
      exact right_ne_zero_of_mul_eq_one hdetM
    exact cancel_rows Em E0 Xm X0 Bl _ hE hX hXmul hX0
  obtain ⟨w, hw, hwe⟩ := order_of_rows Em E0 Fm F0 Pl _ _ hE hF hmul hE0 hF0
  have hPl : Pl.det = levA W hR i ζ P.det := by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]; rfl
  refine ⟨w, hPl ▸ hw, ?_⟩
  have hn : ∀ ℓ, (((-α ℓ + s₀).toNat : ℕ) : ℤ) = -α ℓ + s₀ := fun ℓ => by
    have := hαH ℓ; omega
  have hm : ((((M : ℤ) + s₀).toNat : ℕ) : ℤ) = M + s₀ := by omega
  simp only [hn, hm, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hwe
  linarith
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
