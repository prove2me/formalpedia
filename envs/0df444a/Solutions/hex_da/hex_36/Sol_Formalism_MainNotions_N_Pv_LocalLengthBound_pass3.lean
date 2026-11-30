-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.pass3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:27:08.572612+00:00
-- url     : https://prove2.me/submissions/bdfd5d9e-9d7f-417a-a990-1d30a58dc7e2

import Definitions.hex_a4.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevNOsmul
import Definitions.hex_ec.hex_b7.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusSqComparisonLetter
import Definitions.hex_ce.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemPreG
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c1.hex_78.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_NDl_DL
import Theorems.hex_aa.hex_08.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_NDl_coords
import Theorems.hex_02.hex_32.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_add
import Theorems.hex_a2.hex_7b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_osmul
import Theorems.hex_7a.hex_26.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_sub
import Theorems.hex_64.hex_1a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_sum
import Theorems.hex_a6.hex_d9.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmp_of_mem_X
import Theorems.hex_28.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_genM
import Theorems.hex_da.hex_6c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_kerSub_le
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_linLift
import Theorems.hex_79.hex_8e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_kerSub_coe
import Theorems.hex_a1.hex_4c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pchain_of_gen
import Theorems.hex_e8.hex_9b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pstep_gen
import Theorems.hex_98.hex_8f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_mono
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem
import Theorems.hex_19.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmp_mem_letter
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_90.hex_fb.Thm_Formalism_MainNotions_WachCoordinates_JumpsAtE_mono
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_53.hex_01.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_pchain_DN__5de27a991eb9
import Theorems.hex_5f.hex_32.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_letter_eff9eda2e326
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O LL]
    (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T)
    (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (c : ZMod n) {hh e₂ m : ℕ} {κ : ℤ} {cc : ℝ} (η : ℕ)
    (hM' : ∀ z ∈ W.Nl T (c - 1 - 1 - 1), W.Q ^ hh • W.φD T z ∈ W.N T)
    (hDN : ∃ s : Finset (W.DD T), s.card ≤ m ∧
      (↑s : Set (W.DD T)) ⊆ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1) ∧
      ∃ L kO : ℕ, Module.length O (↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1)) ⧸
          (Xd W T (c - 1 - 1) hh ⊔ Submodule.span O (↑s : Set (W.DD T))).comap
            (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1)).subtype) ≤ (L : ℕ∞) ∧
        lenOl PD (O := O) = kO ∧ (L : ℝ) ≤ cc * kO)
    (C : Submodule LL (T.V ⊗[Qp] B)) [FiniteDimensional LL ↥(DcrisL PD T.ρ (W.emb (c - 1)))]
    (hRk : Module.finrank LL ↥((DcrisL PD T.ρ (W.emb (c - 1))).map C.mkQ) ≤ m)
    {FF : Type} [AddCommGroup FF] [Module O FF] (A : Submodule O FF)
    (d0 : ↥A → T.V ⊗[Qp] BdR) (hd0a : ∀ f g, d0 (f + g) = d0 f + d0 g)
    (hd0s : ∀ (o : O) f, d0 (o • f) = algebraMap O LL o • d0 f)
    (hex : ∀ f, ∃ x ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1),
      (PD.p : LL) ^ e₂ • d0 f - (PD.p : LL) ^ (κ - hh) • ιV PD (LL := LL) (V := T.V)
        (φVB PD (LL := LL) (V := T.V) (φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T x))) ∈
        Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-(η : ℤ))) :
    ∃ (F3 : Submodule O FF) (hF3 : F3 ≤ A),
      Formalism.MainNotions.RamifiedCoefficientChains.S9.PChain (lenOl PD (O := O)) m cc A F3 2 1 ∧
      ∀ f : ↥F3, ∃ ell ∈ (fun z => φVB PD (LL := LL) (V := T.V) (φVB PD (LL := LL) (V := T.V) z)) ''
          Formalism.MainNotions.CrystallineLiftingInputs.Dlat W T (c - 1 - 1 - 1), ell ∈ C ∧
        (PD.p : LL) ^ e₂ • d0 (Submodule.inclusion hF3 f) - (PD.p : LL) ^ κ •
          ιV PD (LL := LL) (V := T.V) (φVB PD (LL := LL) (V := T.V) ell) ∈
          Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-(η : ℤ)) := by
  have hp : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W
  set Fη := Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-(η : ℤ)) with hFη
  set φ1 : (T.V ⊗[Qp] B) →ₗ[LL] (T.V ⊗[Qp] B) := φVB PD (LL := LL) (V := T.V) with hφ1
  set φ2 : (T.V ⊗[Qp] B) →ₗ[LL] (T.V ⊗[Qp] B) := φ1.comp φ1 with hφ2
  set ιv : (T.V ⊗[Qp] B) →ₗ[LL] (T.V ⊗[Qp] BdR) := ιV PD (LL := LL) (V := T.V) with hιv
  set Gx := ιv.comp φ2 with hGx
  set G3 := ιv.comp (φ1.comp φ2) with hG3
  set K3 := preG W T (c - 1 - 1) Gx Fη with hK3

  let R : ↥A → ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1)) → Prop := fun f x =>
    (PD.p : LL) ^ e₂ • d0 f - (PD.p : LL) ^ (κ - hh) • Gx (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (x : W.DD T)) ∈ Fη
  have hex' : ∀ f, ∃ x, R f x := fun f => by
    obtain ⟨x, hx, hx'⟩ := hex f
    exact ⟨⟨x, hx⟩, hx'⟩
  have hadd : ∀ f g x x', R f x → R g x' → R (f + g) (x + x') := by
    intro f g x x' h1 h2
    show _ ∈ Fη
    have e : Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((x + x' : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1))) : W.DD T) =
        Formalism.MainNotions.ArcLiftingSetup.cmpD W T (x : W.DD T) + Formalism.MainNotions.ArcLiftingSetup.cmpD W T (x' : W.DD T) :=
      cmpD_add W T (NDl_N W T x.2) (NDl_N W T x'.2)
    rw [e, hd0a, map_add, smul_add, smul_add]
    have := Fη.add_mem h1 h2
    convert this using 1
    abel
  have hsm : ∀ (o : O) f x, R f x → R (o • f) (o • x) := by
    intro o f x h
    show _ ∈ Fη
    have e : Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((o • x : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1))) : W.DD T) =
        algebraMap O LL o • Formalism.MainNotions.ArcLiftingSetup.cmpD W T (x : W.DD T) :=
      cmpD_osmul W T o (NDl_N W T x.2)
    rw [e, hd0s, map_smul, smul_comm _ (algebraMap O LL o), smul_comm _ (algebraMap O LL o),
      ← smul_sub]
    exact Fη.smul_mem _ h
  have huniq : ∀ f x x', R f x → R f x' → x - x' ∈ K3 := by
    intro f x x' h1 h2
    show Gx (Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((x - x' : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1))) : W.DD T)) ∈ Fη
    rw [Submodule.coe_sub, cmpD_sub W T (NDl_N W T x.2) (NDl_N W T x'.2), map_sub]
    have h := Fη.sub_mem h2 h1
    rw [sub_sub_sub_cancel_left, ← smul_sub] at h
    have h' := Fη.smul_mem ((PD.p : LL) ^ (κ - hh))⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ hp), one_smul] at h'
  obtain ⟨ψ3, hψ3⟩ := linLift K3 R hex' hadd hsm huniq
  obtain ⟨s₂, hs₂, hs₂N, L, kO, hL, hkO, hLc⟩ := hDN
  have ch1 := pchain_DN' W T (c - 1 - 1) hh K3 s₂ hs₂ hs₂N L kO hL hkO hLc A ψ3
  set F3b := kerSub A ψ3 (((Xd W T (c - 1 - 1) hh).comap
    (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1)).subtype).map K3.mkQ) with hF3bdef
  have hF3b : F3b ≤ A := kerSub_le _ _ _

  set Amb := preG W T (c - 1 - 1 - 1) G3 Fη with hAmb
  let R3 : ↥F3b → ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1)) → Prop := fun f y =>
    (PD.p : LL) ^ e₂ • d0 (Submodule.inclusion hF3b f) -
      (PD.p : LL) ^ κ • G3 (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (y : W.DD T)) ∈ Fη
  have hex3 : ∀ f, ∃ y, R3 f y := by
    intro f
    have hf := (mem_kerSub_coe A ψ3 _ (Submodule.inclusion hF3b f)).1 f.2
    obtain ⟨x, hxX, hxe⟩ := Submodule.mem_map.1 hf
    obtain ⟨xf, hRf, hψf⟩ := hψ3 (Submodule.inclusion hF3b f)
    rw [hψf] at hxe
    have hdiff : xf - x ∈ K3 := (Submodule.Quotient.eq K3).1 hxe.symm
    obtain ⟨y, hy, hyx⟩ := cmp_of_mem_X W T hs hR h3 hM' hxX
    refine ⟨⟨y, hy⟩, ?_⟩
    show _ ∈ Fη
    have hk : Gx (Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((xf - x : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1))) :
        W.DD T)) ∈ Fη := hdiff
    rw [Submodule.coe_sub, cmpD_sub W T (NDl_N W T xf.2) (NDl_N W T x.2), map_sub] at hk
    have hGxx : Gx (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (x : W.DD T)) =
        (PD.p : LL) ^ hh • G3 (Formalism.MainNotions.ArcLiftingSetup.cmpD W T y) := by
      have hyx' : Formalism.MainNotions.ArcLiftingSetup.cmpD W T (x : W.DD T) =
          (PD.p : LL) ^ hh • φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T y) := hyx
      rw [hyx']
      simp only [hGx, hG3, LinearMap.comp_apply, map_smul]
      rfl
    have := Fη.add_mem hRf (Fη.smul_mem ((PD.p : LL) ^ (κ - hh)) hk)
    rw [hGxx] at this
    have hsc : (PD.p : LL) ^ (κ - hh) * (PD.p : LL) ^ hh = (PD.p : LL) ^ κ := by
      rw [← zpow_natCast, ← zpow_add₀ hp, sub_add_cancel]
    convert this using 1
    rw [smul_sub, smul_smul, hsc]
    abel
  have hadd3 : ∀ f g y y', R3 f y → R3 g y' → R3 (f + g) (y + y') := by
    intro f g y y' h1 h2
    show _ ∈ Fη
    have e : Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((y + y' : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1))) :
        W.DD T) = Formalism.MainNotions.ArcLiftingSetup.cmpD W T (y : W.DD T) + Formalism.MainNotions.ArcLiftingSetup.cmpD W T (y' : W.DD T) :=
      cmpD_add W T (NDl_N W T y.2) (NDl_N W T y'.2)
    rw [e, map_add, map_add, hd0a, smul_add, smul_add]
    have := Fη.add_mem h1 h2
    convert this using 1
    abel
  have hsm3 : ∀ (o : O) f y, R3 f y → R3 (o • f) (o • y) := by
    intro o f y h
    show _ ∈ Fη
    have e : Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((o • y : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1))) :
        W.DD T) = algebraMap O LL o • Formalism.MainNotions.ArcLiftingSetup.cmpD W T (y : W.DD T) :=
      cmpD_osmul W T o (NDl_N W T y.2)
    rw [e, map_smul, map_smul, hd0s, smul_comm _ (algebraMap O LL o),
      smul_comm _ (algebraMap O LL o), ← smul_sub]
    exact Fη.smul_mem _ h
  have huniq3 : ∀ f y y', R3 f y → R3 f y' → y - y' ∈ Amb := by
    intro f y y' h1 h2
    show G3 (Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((y - y' : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1))) :
      W.DD T)) ∈ Fη
    rw [Submodule.coe_sub, cmpD_sub W T (NDl_N W T y.2) (NDl_N W T y'.2), map_sub]
    have h := Fη.sub_mem h2 h1
    rw [sub_sub_sub_cancel_left, ← smul_sub] at h
    have h' := Fη.smul_mem ((PD.p : LL) ^ κ)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ hp), one_smul] at h'
  obtain ⟨ψ3c, hψ3c⟩ := linLift Amb R3 hex3 hadd3 hsm3 huniq3

  set preC := preG W T (c - 1 - 1 - 1) φ2 C with hpreC
  obtain ⟨d, bF, hbN, hcoord⟩ := NDl_coords W T (c - 1 - 1 - 1) hmod
  have hbN' : ∀ k, bF k ∈ W.N T := fun k => NDl_N W T (hbN k)
  let phA : (Fin d → O) →+ (T.V ⊗[Qp] B) ⧸ C :=
    { toFun := fun α => C.mkQ (φ2 (∑ k, algebraMap O LL (α k) • Formalism.MainNotions.ArcLiftingSetup.cmpD W T (bF k)))
      map_zero' := by simp
      map_add' := fun α β => by
        simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib] }
  have hphA : ∀ (o : O) (α : Fin d → O), phA (o • α) = algebraMap O LL o • phA α := by
    intro o α
    simp only [phA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul, map_mul,
      mul_smul, ← Finset.smul_sum, map_smul]
  have hletter : ∀ k, φ2 (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (bF k)) ∈ DcrisL PD T.ρ (W.emb (c - 1)) := by
    intro k
    have h0 : Formalism.MainNotions.ArcLiftingSetup.cmpD W T (bF k) ∈ DcrisL PD T.ρ (W.emb (c - 1 - 1 - 1)) := by
      rw [Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T (hbN' k)]
      exact Formalism.MainNotions.UnusedSlot80.ArcF.cmp_mem_letter W T _ (hbN' k) (NDl_DL W T (hbN k)).1
    have h2 := Formalism.MainNotions.UnusedSlot80.ArcF.φVB_letter W T _ (Formalism.MainNotions.UnusedSlot80.ArcF.φVB_letter W T _ h0)
    rw [show c - 1 - 1 - 1 + 1 + 1 = c - 1 by ring] at h2
    exact h2
  have hrank : Module.finrank LL ↥(Submodule.span LL (Set.range phA)) ≤ m := by
    have hsub : Submodule.span LL (Set.range phA) ≤ (DcrisL PD T.ρ (W.emb (c - 1))).map C.mkQ := by
      rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [map_sum]
      exact Submodule.sum_mem _ fun k _ => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (hletter k)
    exact (Submodule.finrank_mono hsub).trans hRk
  obtain ⟨s₀, hs₀, hs₀g⟩ := genM phA hphA hrank
  let lin : (Fin d → O) →ₗ[O] ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1)) :=
    Fintype.linearCombination O (fun k => (⟨bF k, hbN k⟩ : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1))))
  have hlin : ∀ α, Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((lin α : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1))) :
      W.DD T) = ∑ k, algebraMap O LL (α k) • Formalism.MainNotions.ArcLiftingSetup.cmpD W T (bF k) := by
    intro α
    simp only [lin, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul]
    rw [cmpD_sum W T _ _ (fun k _ => by
      rw [← algebraMap_smul (LetA O n)]; exact (W.N T).smul_mem _ (hbN' k))]
    exact Finset.sum_congr rfl fun k _ => cmpD_osmul W T _ (hbN' k)
  set sG : Finset (↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1)) ⧸ Amb) :=
    s₀.image (fun α => Amb.mkQ (lin α)) with hsG
  have hsGc : sG.card ≤ m := Finset.card_image_le.trans hs₀
  have hgenz : ∀ z : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1)) ⧸ Amb,
      z ∈ preC.map Amb.mkQ ⊔ Submodule.span O (↑sG : Set _) := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Amb z
    obtain ⟨α, hα⟩ := hcoord y y.2
    obtain ⟨σ, hσ, hφ0⟩ := hs₀g α
    have hy' : y - lin σ ∈ preC := by
      show φ2 (Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((y - lin σ : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1))) :
        W.DD T)) ∈ C
      rw [Submodule.coe_sub, cmpD_sub W T (NDl_N W T y.2) (NDl_N W T (lin σ).2), hα, hlin]
      have h0 : C.mkQ (φ2 (∑ k, algebraMap O LL ((α - σ) k) • Formalism.MainNotions.ArcLiftingSetup.cmpD W T (bF k))) = 0 :=
        hφ0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      convert h0 using 2
      simp only [Pi.sub_apply, map_sub, sub_smul, Finset.sum_sub_distrib]
    have hm1 : Amb.mkQ (y - lin σ) ∈ preC.map Amb.mkQ := Submodule.mem_map_of_mem hy'
    have hm2 : Amb.mkQ (lin σ) ∈ Submodule.span O (↑sG : Set _) := by
      have h := Submodule.mem_map_of_mem (f := Amb.mkQ ∘ₗ lin) hσ
      rw [Submodule.map_span] at h
      rw [hsG, Finset.coe_image]
      exact h
    have e : Submodule.Quotient.mk y = Amb.mkQ (y - lin σ) + Amb.mkQ (lin σ) := by
      rw [← map_add, sub_add_cancel]; rfl
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hm1) (Submodule.mem_sup_right hm2)
  have ch2 := pchain_of_gen (pstep_gen (lenO := lenOl PD (O := O)) (m := m) (c := cc) F3b ψ3c
    (preC.map Amb.mkQ) sG hsGc (fun a => hgenz _))
  set F3 := kerSub F3b ψ3c (preC.map Amb.mkQ) with hF3def
  have hF3' : F3 ≤ F3b := kerSub_le _ _ _
  refine ⟨F3, hF3'.trans hF3b, (ch1.trans ch2).mono (by norm_num) (by norm_num), fun f => ?_⟩
  set f3b : ↥F3b := Submodule.inclusion hF3' f
  have hker := (mem_kerSub_coe F3b ψ3c _ f3b).1 f.2
  obtain ⟨y', hy'C, hy'e⟩ := Submodule.mem_map.1 hker
  obtain ⟨yf, hR3f, hψf⟩ := hψ3c f3b
  rw [hψf] at hy'e
  have hdiff : yf - y' ∈ Amb := (Submodule.Quotient.eq Amb).1 hy'e.symm
  have hdiff' : G3 (Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((yf - y' : ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1))) :
      W.DD T)) ∈ Fη := hdiff
  rw [Submodule.coe_sub, cmpD_sub W T (NDl_N W T yf.2) (NDl_N W T y'.2), map_sub] at hdiff'
  refine ⟨φ2 (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (y' : W.DD T)),
    ⟨Formalism.MainNotions.ArcLiftingSetup.cmpD W T (y' : W.DD T), ⟨(y' : W.DD T), NDl_N W T y'.2, NDl_DL W T y'.2,
      Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T _⟩, rfl⟩, hy'C, ?_⟩
  have e2 : Submodule.inclusion (hF3'.trans hF3b) f = Submodule.inclusion hF3b f3b := rfl
  rw [e2]
  have := Fη.add_mem hR3f (Fη.smul_mem ((PD.p : LL) ^ κ) hdiff')
  convert this using 1
  simp only [hG3, LinearMap.comp_apply, smul_sub]
  abel
end Formalism.MainNotions.N.Pv.LocalLengthBound
