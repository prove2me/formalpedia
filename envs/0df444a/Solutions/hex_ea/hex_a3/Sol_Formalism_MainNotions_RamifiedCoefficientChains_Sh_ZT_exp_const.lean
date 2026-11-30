-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.exp_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:15.505979+00:00
-- url     : https://prove2.me/submissions/383b2ff5-445d-4303-bef4-b1a967f21976

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
import Theorems.hex_32.hex_70.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_conv_sub
import Theorems.hex_39.hex_ae.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_conv_one
import Theorems.hex_cc.hex_73.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_conv_delta
import Theorems.hex_00.hex_2b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_conv_cancel
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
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
open Classical
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
theorem _root_.solution (hA : CaseA W) (hR : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ExpRules W) (hT : IsCrys PD T.ρ) {i : ZMod n} {ζ : LL}
    (hζ : IsPrimitiveRoot ζ PD.p) {z : W.DD T} {a : LetA O n} (hx : a • z ∈ W.N T) {K X : ℕ}
    (U : PowerSeries LL) (hU : IsUnit U) (hlev : W.lev i ζ a = PowerSeries.X ^ K * U)
    (C : T.V ⊗[Qp] BdR)
    (hTH : (∀ r : ℤ, r < 0 → W.levN T i ζ ⟨a • z, hx⟩ r = 0) ∧
      ∀ r : ℕ, r < K + X → W.levN T i ζ ⟨a • z, hx⟩ (r : ℤ) = PowerSeries.coeff r (W.lev i ζ a) • C)
    {d : ℤ → T.V ⊗[Qp] BdR} (hd : Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T i ζ z d) :
    ∀ s : ℤ, s < X → d s = if s = 0 then C else 0 := by
  have hRR := hR hA T hT i ζ hζ
  have hd2 := hRR.2.2.2.2.1 a z d hd
  have h1x : (1 : LetA O n) • (a • z) ∈ W.N T := by rwa [one_smul]
  have hd3 : Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T i ζ (a • z) (fun k => W.levN T i ζ ⟨a • z, hx⟩ k) := by
    refine ⟨W.levN_supp T i ζ _, 1, h1x, by rw [map_one]; exact one_ne_zero, fun k => ?_⟩
    have : (⟨(1 : LetA O n) • (a • z), h1x⟩ : ↥(W.N T)) = ⟨a • z, hx⟩ := Subtype.ext (one_smul _ _)
    rw [this, map_one, conv_one]
  have heq := (hRR.1 (a • z) 1 h1x (by rw [map_one]; exact one_ne_zero)).unique hd2 hd3
  obtain ⟨md, hmd⟩ := hd.1
  have hδ : ∀ k < (0 : ℤ), (fun k : ℤ => if k = 0 then C else 0) k = 0 := fun k hk => if_neg (by omega)
  have hcc : PowerSeries.constantCoeff U ≠ 0 := (hU.map PowerSeries.constantCoeff).ne_zero
  have key := conv_cancel (W.lev i ζ a) U K X hlev hcc (e := d - fun k : ℤ => if k = 0 then C else 0)
    (m := min md 0) (fun k hk => by simp only [Pi.sub_apply]; rw [hmd k (by omega), if_neg (by omega), sub_self])
    (fun r hr => by
      rw [conv_sub (W.lev i ζ a) hmd hδ, conv_delta, show conv (W.lev i ζ a) d r = W.levN T i ζ ⟨a • z, hx⟩ r from
        congrFun heq r]
      split_ifs with h0
      · rw [hTH.1 r h0, sub_self]
      · have hr' : r = ((r.toNat : ℕ) : ℤ) := by omega
        rw [hr', hTH.2 r.toNat (by omega), Int.toNat_natCast, sub_self])
  intro s hs
  have := key s hs
  simp only [Pi.sub_apply, sub_eq_zero] at this
  exact this
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
