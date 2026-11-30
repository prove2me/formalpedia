-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UGen.lev_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:08:45.316375+00:00
-- url     : https://prove2.me/submissions/595a5618-cde9-4bc8-aee9-92419e1a2d38

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_8d.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_GenOfKiller
import Definitions.hex_af.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevAtOf
import Theorems.hex_8e.hex_2e.Thm_Formalism_MainNotions_UnusedSlot80_UGen_numI_upd
import Theorems.hex_04.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_UGen_denI_upd
import Theorems.hex_36.hex_58.Thm_Formalism_MainNotions_UnusedSlot80_UGen_aev_fixed
import Theorems.hex_1f.hex_46.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UGen__E_const_8bb437bce1f1
import Theorems.hex_59.hex_49.Thm_Formalism_MainNotions_UnusedSlot80_UGen_lE_eq
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_50.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_KL_aeval_lE
import Theorems.hex_95.hex_71.Thm_Formalism_MainNotions_UnusedSlot80_KL_aeval_mul_apply
import Theorems.hex_91.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_aeval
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
local notation "aev" => Polynomial.aeval (AlgHom.toLinearMap (W.γE W.gam) : Module.End O W.EE)
namespace Formalism.MainNotions.UnusedSlot80.UGen
theorem _root_.solution (hKL : KillerLevCore W) (hS : PsStable W)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5 : 5 ≤ PD.p) (a : ZMod n) (ell : ℕ) (H : ℕ → ℕ) (M : ℕ)
    (hM : ∀ s < ell, H s ≤ M) (y : W.EE) (hy : InId W a ell (fun t => -((H t : ℕ) : ℤ)) y)
    (s : ℕ) (hs : s < ell) (hInv : InvLevAt W s) :
    ∃ (κ : ℕ) (x : O), InId W a ell (Function.update (fun t => -((H t : ℕ) : ℤ)) s (H s))
      (lE W κ * PPγ W ell (Finset.Ico (-(M : ℤ)) M) y - ιE (letE a) * algebraMap O W.EE x) := by
  set α0 : ℕ → ℤ := fun t => -((H t : ℕ) : ℤ) with hα0
  set JS : Finset ℤ := Finset.Ico (-(M : ℤ)) M with hJS
  set Fp : ℤ → Polynomial O := fun i => Polynomial.X ^ (PD.p ^ ell) -
    Polynomial.C (((W.χΓ W.gam) ^ (i * (PD.p : ℤ) ^ ell) : Oˣ) : O) with hFp
  set Sg : Polynomial O := ∑ k ∈ Finset.range (PD.p ^ ell), Polynomial.X ^ k with hSg
  have hPP : PPO W ell JS = (∏ i ∈ JS.erase 0, Fp i) * Sg := rfl
  obtain ⟨-, hK⟩ := hKL hCA ell JS
  by_cases hH0 : H s = 0
  · refine ⟨0, 0, ?_⟩
    have e : Function.update α0 s ((H s : ℕ) : ℤ) = α0 := by
      rw [Function.update_eq_self_iff, hα0]; simp [hH0]
    rw [e, map_zero, mul_zero, sub_zero, lE, pow_zero, one_mul]
    exact inId_aeval W hS _ y hy
  have hH1 : 1 ≤ H s := Nat.one_le_iff_ne_zero.mpr hH0
  set Sm : Finset ℤ := Finset.Ico (-((H s : ℕ) : ℤ)) 0 with hSm
  set Sp : Finset ℤ := Finset.Ico 1 ((H s : ℕ) : ℤ) with hSp
  have hMs := hM s hs
  have hsub : Sm ∪ Sp ⊆ JS.erase 0 := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_Ico, hSm, hSp] at hi
    simp only [Finset.mem_erase, Finset.mem_Ico, hJS]
    omega
  have hdisj : Disjoint Sm Sp := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Ico, hSm, hSp] at h1 h2
    omega
  set Rest : Finset ℤ := JS.erase 0 \ (Sm ∪ Sp)
  have hPP' : PPO W ell JS = (∏ i ∈ Sp, Fp i) * (Sg * ((∏ i ∈ Sm, Fp i) * ∏ i ∈ Rest, Fp i)) := by
    rw [hPP, ← Finset.prod_sdiff hsub, Finset.prod_union hdisj]
    ring

  set y₁ := aev (∏ i ∈ Rest, Fp i) y with hy₁
  have hy₁m : InId W a ell α0 y₁ := inId_aeval W hS _ y hy

  obtain ⟨κ₁, h₁⟩ := (hK a α0 s hs y₁ hy₁m).2.2 (H s)
  have e1 : α0 s + ((H s : ℕ) : ℤ) = 0 := by simp [hα0]
  have e1' : Finset.Ico (α0 s) (α0 s + ((H s : ℕ) : ℤ)) = Sm := by rw [e1]
  rw [e1', e1] at h₁
  set y₂ := lE W κ₁ * aev (∏ i ∈ Sm, Fp i) y₁ with hy₂
  set α1 := Function.update α0 s 0 with hα1

  set Gg := aev Sg y₂ with hGg
  have hGm : InId W a ell α1 Gg := inId_aeval W hS _ y₂ h₁
  obtain ⟨κ₂, h₂⟩ := (hK a α1 s hs y₂ h₁).2.2 1
  have e2 : α1 s = 0 := by rw [hα1, Function.update_self]
  have hF0 : (∏ i ∈ Finset.Ico (α1 s) (α1 s + ((1 : ℕ) : ℤ)), Fp i) = Polynomial.X ^ (PD.p ^ ell) - 1 := by
    have hI : Finset.Ico (0 : ℤ) (0 + ((1 : ℕ) : ℤ)) = {0} := by ext i; simp; omega
    rw [e2, hI, Finset.prod_singleton]
    simp [hFp]
  rw [hF0, e2] at h₂
  have hupd1 : Function.update α1 s (0 + ((1 : ℕ) : ℤ)) = Function.update α0 s 1 := by
    rw [hα1, Function.update_idem]; norm_num
  rw [hupd1] at h₂
  have hγG : W.γE W.gam Gg - Gg = aev (Polynomial.X ^ (PD.p ^ ell) - 1 : Polynomial O) y₂ := by
    rw [← mul_geom_sum, aeval_mul_apply, ← hSg, ← hGg, map_sub, LinearMap.sub_apply,
      Polynomial.aeval_X, map_one, AlgHom.toLinearMap_apply, Module.End.one_apply]
  rw [← hγG] at h₂

  have hT : s ∉ (Finset.range ell).erase s := by simp
  have hGfr : InFr W a 1 (∏ t ∈ (Finset.range ell).erase s, ps W t ^ H t) Gg := by
    have := hGm
    unfold InId at this
    have en := numI_upd W H ell s hs 0
    have ed := denI_upd W H ell s hs 0
    simp only [numI, denI] at en ed
    rw [← hα0, ← hα1] at en ed
    rw [en, ed] at this
    simpa using this
  have hγfr : InFr W a (ps W s) (∏ t ∈ (Finset.range ell).erase s, ps W t ^ H t)
      (lE W κ₂ * (W.γE W.gam Gg - Gg)) := by
    have := h₂
    unfold InId at this
    have en := numI_upd W H ell s hs 1
    have ed := denI_upd W H ell s hs 1
    simp only [numI, denI] at en ed
    rw [← hα0] at en ed
    rw [en, ed] at this
    simpa using this
  obtain ⟨κ₃, x, hx⟩ := hInv hCA h5 a _ H hT Gg hGfr ⟨κ₂, hγfr⟩

  set Z := lE W κ₃ * Gg - ιE (letE a) * algebraMap O W.EE x with hZ
  set α2 := Function.update α0 s 1 with hα2
  have hZm : InId W a ell α2 Z := by
    unfold InId
    have en := numI_upd W H ell s hs 1
    have ed := denI_upd W H ell s hs 1
    simp only [numI, denI] at en ed
    rw [← hα0, ← hα2] at en ed
    rw [en, ed]
    simpa using hx
  obtain ⟨κ₄, h₄⟩ := (hK a α2 s hs Z hZm).2.2 (H s - 1)
  have e4 : α2 s + ((H s - 1 : ℕ) : ℤ) = ((H s : ℕ) : ℤ) := by
    rw [hα2, Function.update_self]; push_cast [Nat.cast_sub hH1]; ring
  have e4' : Finset.Ico (α2 s) (α2 s + ((H s - 1 : ℕ) : ℤ)) = Sp := by
    rw [e4, hα2, Function.update_self]
  rw [e4', e4, hα2, Function.update_idem] at h₄
  refine ⟨κ₄ + κ₃ + κ₁, ((PD.p : ℕ) : O) ^ κ₄ * (Polynomial.eval 1 (∏ i ∈ Sp, Fp i)) * x, ?_⟩
  convert h₄ using 1
  have hfix := aev_fixed W (∏ i ∈ Sp, Fp i) _ (γE_const W a x)
  have hmain : aev (∏ i ∈ Sp, Fp i) Gg = lE W κ₁ * PPγ W ell JS y := by
    rw [PPγ, hPP', aeval_mul_apply, aeval_mul_apply, aeval_mul_apply, ← hy₁, ← aeval_lE, ← aeval_lE,
      ← hy₂]
  rw [hZ, map_sub, aeval_lE, hmain, hfix, Algebra.smul_def, lE_eq, lE_eq, lE_eq, lE_eq]
  simp only [map_mul, map_pow, pow_add]
  ring
end Formalism.MainNotions.UnusedSlot80.UGen
