-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.TC.C_typeT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:29:35.165484+00:00
-- url     : https://prove2.me/submissions/7ec0d6c9-ac52-4648-9725-181eff0b57d9

import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_4c.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsBis
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_e2.hex_1e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsUnitPi0InEE
import Theorems.hex_7a.hex_91.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_inFr_congr
import Theorems.hex_fc.hex_4e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_inFr_mulO
import Theorems.hex_17.hex_43.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_inFr_lE
import Theorems.hex_16.hex_1c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_inFr_den
import Theorems.hex_f9.hex_7f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_inFr_div
import Theorems.hex_60.hex_4c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_dv_eq_sum
import Theorems.hex_ef.hex_27.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_lam_mem_Ps
import Theorems.hex_a8.hex_96.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_prod_range_ite
import Theorems.hex_68.hex_d8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_num0
import Theorems.hex_cb.hex_19.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_den0
import Theorems.hex_91.hex_91.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_numS
import Theorems.hex_1b.hex_a6.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_denS
import Theorems.hex_fc.hex_85.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_den_dvd_Lam
import Theorems.hex_d7.hex_9c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_isUnit_pi0_in_EE
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_e7.hex_64.Thm_Formalism_CL_CSharpG_gen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_bc.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LiftsAtT_mono
import Theorems.hex_d2.hex_e8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_RepVV_congr
import Theorems.hex_d3.hex_b1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_alg_inj
import Theorems.hex_b9.hex_02.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_map_smulA
import Theorems.hex_73.hex_cb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_gamma_fraction_in_ideal
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_34.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_letE_a31227fbc73d
import Theorems.hex_8b.hex_1b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__E___709e57e935e1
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.TC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable [FiniteDimensional Qp LL]
variable (A : ArcP n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (c : ZMod n) {d : ℕ} (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (k₀ : Fin d)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.TC
theorem _root_.solution (hA : A.OK) (hc : c ∈ A.cuts)
    (hthick : ∀ s < A.len c, (A.ty (c - (s : ZMod n))).thick) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (hl : 5 ≤ PD.p)
    (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hSec : ArcSecMapCoreT W) (hGL : ArcGamLiftCoreT W) (hFL : ArcFilLowCoreT W)
    (hArc : ArcCore W) (hW₁ : Win W A T₁) (hW₂ : Win W A T₂)
    (hb : IsHor W T₂ (c - ((A.len c : ℕ) : ZMod n)) b sol)
    (Si : Finset ℕ) (hSi : ∀ s ∈ Si, s < A.len c ∧ ∃ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.up bs)
    {d₁ : ℕ} (b₁ : Fin d₁ → W.DD T₁) (sol₁ : Fin d₁ → ℕ → Fin d₁ → LL)
    (hb₁ : IsHor W T₁ (c - ((A.len c : ℕ) : ZMod n)) b₁ sol₁) (c₁ : Fin d₁ → O) (s₀ : ℕ)
    (hlt : ∀ s ∈ Si, ∀ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.up bs →
      dvO W T₁ (A.len c) b₁ c₁ ∈ FilS W T₁ c s bs)
    (hpr : Formalism.MainNotions.TruncatedSeriesCountingBounds.crisMap B F.f (dvO W T₁ (A.len c) b₁ c₁) =
      ((PD.p : LL) ^ s₀) • dv W T₂ (A.len c) b (Pi.single k₀ 1))
    (f : W.EE) (hf : InFr W c 1 (∏ s ∈ Si, ps W s ^ (match A.ty (c - (s : ZMod n)) with
        | .up bs => bs | _ => 0)) f)
    (hdown : ∀ s < A.len c, ∀ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.down bs →
      ∃ (κ : ℕ) (x : O), InFr W c (ps W s ^ (bs + A.S)) (∏ s' ∈ Si, ps W s' ^ (match A.ty (c - (s' : ZMod n)) with
        | .up bs' => bs' | _ => 0))
        (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x))
    (hup : ∀ s < A.len c, s ∉ Si → ∀ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.up bs →
      ∃ (κ : ℕ) (x : O), InFr W c (ps W s ^ A.η) (∏ s' ∈ Si, ps W s' ^ (match A.ty (c - (s' : ZMod n)) with
        | .up bs' => bs' | _ => 0))
        (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x)) :
    LiftsAtT W A F c b sol k₀ f (s₀ + A.σ PD.p) := by
  classical
  have hjl := hA.2.2.2.1 c hc
  have hSec' := hSec hcase hl A hA c hc (A.len c) hjl le_rfl
  have hGL' := hGL hcase hl A hA c hc (A.len c) hjl le_rfl
  have hFL' := hFL hcase hl A hA c hc (A.len c) hjl le_rfl
  simp only [sub_add_cancel] at hSec' hGL' hFL'

  let m : ℕ → ℕ := fun s => match A.ty (c - (s : ZMod n)) with | .up bs => bs | _ => 0
  have hm : ∀ s ∈ Si, ∀ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.up bs → m s = bs := by
    intro s _ bs h
    simp only [m, h]
  have hsub : Si ⊆ Finset.range (A.len c) := fun s hs => Finset.mem_range.2 (hSi s hs).1
  have hdenE : ∏ t ∈ Finset.range (A.len c), ps W t ^ (if t ∈ Si then m t else 0) = ∏ s ∈ Si, ps W s ^ m s :=
    prod_range_ite W _ Si hsub m
  have hf' : InFr W c 1 (∏ s ∈ Si, ps W s ^ m s) f := hf
  obtain ⟨R, hR, hΛ⟩ := den_dvd_Lam W A hA hc Si hSi m hm

  have hu := isUnit_pi0_in_EE W hcase hP9 hW₁.1
  obtain ⟨U, hU⟩ := hu

  let α₀ : ℕ → ℤ := fun t => -(((if t ∈ Si then m t else 0 : ℕ)) : ℤ)
  have hf₀ : InId W c (A.len c) α₀ f :=
    inFr_congr W (num0 W _ Si m).symm ((den0 W _ Si m).trans hdenE).symm hf'
  have hg₀ := (gamma_fraction_in_ideal W hcase hP9 c (A.len c) α₀ f hf₀).2
  let f₂ : W.EE := ((U⁻¹ : W.EEˣ) : W.EE) * (W.γE W.gam f - f)
  have hγf : W.γE W.gam f - f = algebraMap (LetA O n) W.EE W.π₀ * f₂ := by
    simp only [f₂, ← hU, Units.mul_inv_cancel_left]
  have hf₂ : InFr W c 1 (∏ s ∈ Si, ps W s ^ m s) f₂ := by
    refine inFr_div W (hU ▸ U.isUnit) ?_
    rw [← hγf]
    exact inFr_congr W (congrArg (W.π₀ * ·) (num0 W _ Si m)) ((den0 W _ Si m).trans hdenE) hg₀
  have hfΛ : ∀ x : O, InFr W c 1 (abelian₂ W A c (A.len c)) (f * algebraMap O W.EE x) :=
    fun x => inFr_den W hR hΛ (inFr_mulO W x hf')
  have hf₂Λ : ∀ x : O, InFr W c 1 (abelian₂ W A c (A.len c)) (f₂ * algebraMap O W.EE x) :=
    fun x => inFr_den W hR hΛ (inFr_mulO W x hf₂)

  have mono : ∀ (s κ : ℕ) (α : ℕ → ℤ), InId W c (A.len c) α (lE W κ * f₂) →
      dvO W T₁ (A.len c) b₁ c₁ ∈ FilS W T₁ c s (-(α s)) →
      ∃ κ : ℕ, SecIn W c (A.len c) (fun α c₀ => dvO W T₁ (A.len c) b₁ c₀ ∈ FilS W T₁ c s (-(α s)))
        (fun k => lE W κ * (f₂ * algebraMap O W.EE (c₁ k))) := fun s κ α h1 h2 =>
    ⟨κ, 1, fun _ => lE W κ * f₂, fun _ => c₁, fun _ => α, fun _ => ⟨h1, h2⟩, fun k => by simp [mul_assoc]⟩
  have gen : ∀ (s : ℕ), s < A.len c → s ∉ Si → ∀ (K κ : ℕ) (x : O),
      InFr W c (ps W s ^ K) (∏ s' ∈ Si, ps W s' ^ m s')
        (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x) →
      dvO W T₁ (A.len c) b₁ c₁ ∈ FilS W T₁ c s (-(K : ℤ)) →
      ∃ κ : ℕ, SecIn W c (A.len c) (fun α c₀ => dvO W T₁ (A.len c) b₁ c₀ ∈ FilS W T₁ c s (-(α s)))
        (fun k => lE W κ * (f₂ * algebraMap O W.EE (c₁ k))) := by
    intro s hs hsSi K κ x hy hfil
    let α : ℕ → ℤ := fun t => if t = s then (K : ℤ) else -(((if t ∈ Si then m t else 0 : ℕ)) : ℤ)
    have hyα : InId W c (A.len c) α (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x) :=
      inFr_congr W (numS W _ Si m hs K).symm ((denS W _ Si m hsSi K).trans hdenE).symm hy
    have hg := (gamma_fraction_in_ideal W hcase hP9 c (A.len c) α _ hyα).2
    have e1 : W.γE W.gam (lE W κ) = lE W κ := by simp [lE]
    have e2 : W.γE W.gam (algebraMap (LetA O n) W.EE (letE c)) = algebraMap (LetA O n) W.EE (letE c) := by
      rw [GS.γE_ι, GS.γA_letE]
    have e3 : W.γE W.gam (algebraMap O W.EE x) = algebraMap O W.EE x := AlgHom.commutes _ x
    have hγy : W.γE W.gam (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x) -
        (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x) =
        algebraMap (LetA O n) W.EE W.π₀ * (lE W κ * f₂) := by
      rw [map_sub, map_mul, map_mul, e1, e2, e3]
      linear_combination (lE W κ) * hγf
    rw [hγy] at hg
    have h2 : InFr W c (ps W s ^ K) (∏ s' ∈ Si, ps W s' ^ m s') (lE W κ * f₂) :=
      inFr_div W (hU ▸ U.isUnit)
        (inFr_congr W (congrArg (W.π₀ * ·) (numS W _ Si m hs K)) ((denS W _ Si m hsSi K).trans hdenE) hg)
    refine mono s κ α (inFr_congr W (numS W _ Si m hs K).symm ((denS W _ Si m hsSi K).trans hdenE).symm h2) ?_
    have : α s = (K : ℤ) := by simp [α]
    rw [this]
    exact hfil
  have hlev : ∀ s < A.len c, ∃ κ : ℕ, SecIn W c (A.len c)
      (fun α c₀ => dvO W T₁ (A.len c) b₁ c₀ ∈ FilS W T₁ c s (-(α s)))
      (fun k => lE W κ * (f₂ * algebraMap O W.EE (c₁ k))) := by
    intro s hs
    by_cases hsSi : s ∈ Si
    · obtain ⟨-, bs, hty⟩ := hSi s hsSi
      refine mono s 0 α₀ ?_ ?_
      · have e : lE W 0 * f₂ = f₂ := by simp [lE]
        rw [e]
        exact inFr_congr W (num0 W _ Si m).symm ((den0 W _ Si m).trans hdenE).symm hf₂
      · have e : -(α₀ s) = (bs : ℤ) := by simp [α₀, hsSi, hm s hsSi bs hty]
        rw [e]
        exact hlt s hsSi bs hty
    · have hth := hthick s hs
      have hfil := (hFL' T₁ hW₁ d₁ b₁ sol₁ hb₁ c₁ s hs).1
      cases hty : A.ty (c - (s : ZMod n)) with
      | thin => rw [hty] at hth; exact absurd hth (by simp [Formalism.MainNotions.LocalTheoryWindows.LT.thick])
      | up bs =>
        obtain ⟨κ, x, hκ⟩ := hup s hs hsSi bs hty
        refine gen s hs hsSi A.η κ x hκ (hfil _ fun a ha => ?_)
        rw [hty] at ha
        simp only [Formalism.MainNotions.LocalTheoryWindows.LT.win, Set.mem_union, Set.mem_Icc] at ha
        omega
      | down bs =>
        obtain ⟨κ, x, hκ⟩ := hdown s hs bs hty
        have hok := hA.2.2.2.2.1 (c - (s : ZMod n))
        rw [hty] at hok
        simp only [Formalism.MainNotions.LocalTheoryWindows.LT.ok] at hok
        refine gen s hs hsSi (bs + A.S) κ x hκ (hfil _ fun a ha => ?_)
        rw [hty] at ha
        simp only [Formalism.MainNotions.LocalTheoryWindows.LT.win, Set.mem_union, Set.mem_Icc] at ha
        push_cast
        omega

  have hγg : ∀ k, W.γE W.gam (f * algebraMap O W.EE (c₁ k)) - f * algebraMap O W.EE (c₁ k) =
      algebraMap (LetA O n) W.EE W.π₀ * (f₂ * algebraMap O W.EE (c₁ k)) := by
    intro k
    rw [map_mul, AlgHom.commutes]
    linear_combination (algebraMap O W.EE (c₁ k)) * hγf
  obtain ⟨w, hwI, hwP, hwR⟩ := hGL' T₁ hW₁ d₁ b₁ sol₁ hb₁
    (fun k => f * algebraMap O W.EE (c₁ k)) (fun k => hfΛ (c₁ k))
    ⟨fun k => f₂ * algebraMap O W.EE (c₁ k), hγg, fun k => hf₂Λ (c₁ k), hlev⟩

  obtain ⟨hFP, μ, hμ, hsec⟩ := hSec' T₁ T₂ F hW₁ hW₂ d₁ b₁ sol₁ hb₁ d b sol hb
  have hT₂ := hsec w (fun k => lE W (A.σ PD.p) * (f * algebraMap O W.EE (c₁ k))) hwP
    (fun k => inFr_lE W _ (hfΛ (c₁ k))) hwR

  have hAC := hArc hcase hl A hA c hc (A.len c) hjl le_rfl
  simp only [sub_add_cancel] at hAC
  obtain ⟨-, hAC⟩ := hAC
  have hPN₁ := (hAC T₁ hW₁).1
  have hli := ((hAC T₂ hW₂).2.2.2 d b sol hb).1.1

  have hcoef : ∀ k, ∑ m', c₁ m' * μ m' k = if k = k₀ then ((PD.p : ℕ) : O) ^ s₀ else 0 := by
    have e1 : Formalism.MainNotions.TruncatedSeriesCountingBounds.crisMap B F.f (dvO W T₁ (A.len c) b₁ c₁) =
        ∑ k, algebraMap O LL (∑ m', c₁ m' * μ m' k) • dv W T₂ (A.len c) b (Pi.single k 1) := by
      have h0 : dvO W T₁ (A.len c) b₁ c₁ =
          ∑ m', algebraMap O LL (c₁ m') • dv W T₁ (A.len c) b₁ (Pi.single m' 1) := dv_eq_sum W T₁ _ b₁ _
      have h2 : ∀ m', dvO W T₂ (A.len c) b (μ m') =
          ∑ k, algebraMap O LL (μ m' k) • dv W T₂ (A.len c) b (Pi.single k 1) := fun m' => dv_eq_sum W T₂ _ b _
      rw [h0, map_sum]
      simp_rw [map_smul, hμ, h2, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [map_sum, map_mul, Finset.sum_smul]
    have e2 : ((PD.p : LL) ^ s₀) • dv W T₂ (A.len c) b (Pi.single k₀ 1) =
        ∑ k, (if k = k₀ then (PD.p : LL) ^ s₀ else 0) • dv W T₂ (A.len c) b (Pi.single k 1) := by
      simp [ite_smul]
    have hz : ∑ k, (algebraMap O LL (∑ m', c₁ m' * μ m' k) - if k = k₀ then (PD.p : LL) ^ s₀ else 0) •
        dv W T₂ (A.len c) b (Pi.single k 1) = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, ← e1, ← e2, hpr, sub_self]
    intro k
    have hk := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli
      (fun k => algebraMap O LL (∑ m', c₁ m' * μ m' k) - if k = k₀ then (PD.p : LL) ^ s₀ else 0) hz k)
    apply TypesA.alg_inj W
    rw [hk]
    split_ifs <;> simp
  refine ⟨w, 0, hwI, ⟨abelian₂ W A c (A.len c) * abelian₂ W A c (A.len c),
    Submonoid.mul_mem _ (lam_mem_Ps W A c _) (lam_mem_Ps W A c _), ?_⟩, ?_,
    ⟨0, (W.NΔ T₂).zero_mem, smul_zero _, (smul_zero _).symm⟩, ?_⟩
  · obtain ⟨y, hy, hyw⟩ := hwP
    rw [mul_smul, hyw, one_smul]
    exact hPN₁ y hy
  · have h := hFP _ hwP
    rwa [TypesA.map_smulA] at h
  · refine TypesA.RepVV_congr W hT₂ (sub_zero _).symm fun k => ?_
    have h1 : ∑ m', lE W (A.σ PD.p) * (f * algebraMap O W.EE (c₁ m')) * algebraMap O W.EE (μ m' k) =
        lE W (A.σ PD.p) * f * algebraMap O W.EE (∑ m', c₁ m' * μ m' k) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m' _ => by rw [map_mul]; ring
    rw [h1, hcoef k]
    split_ifs
    · simp only [lE, map_pow, map_natCast, pow_add]
      ring
    · simp
end Formalism.MainNotions.N.FrobeniusPowerSeries.TC
