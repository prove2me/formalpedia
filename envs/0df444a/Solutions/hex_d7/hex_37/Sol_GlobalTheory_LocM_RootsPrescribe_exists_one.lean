-- Prove2me | solution 1 for GlobalTheory.LocM.RootsPrescribe.exists_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:02:19.413574+00:00
-- url     : https://prove2.me/submissions/97cabced-c6f1-41dc-9e4a-3ca07b8b9fa5

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_31.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLimitPointTateIsoSequence
import Definitions.hex_3d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHolds
import Theorems.hex_fb.hex_59.Thm_GlobalTheory_LocM_RootsPrescribe_exists_smul_of_mem_of_coprime
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_ed.hex_33.Thm_GlobalTheory_Conv_ev_congr
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_77.hex_ed.Thm_GlobalTheory_FlagMod_ev_congr
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_b8.hex_15.Thm_GlobalTheory_SS_WtRat_ev_congr
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_SimAlg_sim_group
import Theorems.hex_8b.hex_f9.Thm_GlobalTheory_SimMult_exists_sim_trivial_of_mult
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ed.hex_66.Thm_GlobalTheory_exists_sim_lift
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.RootsPrescribe
namespace GlobalTheory.LocM.RootsPrescribe
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    (l : Level H) {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q} {e : ℕ → Q → Q → kˣ → Prop}
    (I : TateIso Dw k Q act e) (hpq : 1 ≤ Dw.p + Dw.q) {m : ℕ} (hm : 0 < m) {w : kˣ}
    (hw : IsPrimitiveRoot w (l.A * m)) (hA : w ^ m = I.ζ l.A) :
    ∃ I' : TateIso Dw k Q act e, I'.ζ (l.A * m) = w ∧ (∀ a, I'.ev l.A a = I.ev l.A a) ∧
      ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La), I'.ev l.M a = I.ev l.M a := by
  have hN : 0 < l.A * m := Nat.mul_pos l.A_pos hm
  have hM : 0 < l.M := by have := l.three_le; omega
  have : NeZero (l.A * m) := ⟨hN.ne'⟩
  have hζ : IsPrimitiveRoot ((I.ζ (l.A * m) : kˣ) : k) (l.A * m) := IsPrimitiveRoot.coe_units_iff.2 (I.ζ_prim _ hN)
  obtain ⟨i, -, hi, hiz⟩ := (hζ.isPrimitiveRoot_iff).1 (IsPrimitiveRoot.coe_units_iff.2 hw)
  have hiz' : I.ζ (l.A * m) ^ i = w := Units.ext (by rw [Units.val_pow_eq_pow_val, hiz])
  have hi1 : (l.A : ℤ) ∣ (i : ℤ) - 1 := by
    rw [← (I.ζ_prim l.A l.A_pos).zpow_eq_one_iff_dvd, zpow_sub, zpow_one, zpow_natCast, mul_inv_eq_one]
    conv_lhs => rw [← I.ζ_pow l.A m l.A_pos hm, ← pow_mul, mul_comm m, pow_mul, hiz', hA]
  obtain ⟨g, hg, -, hgM, hgA⟩ := GlobalTheory.SimMult.exists_sim_trivial_of_mult GlobalTheory.SimAlg.sim_group GlobalTheory.exists_sim_lift E H Dw
    l (l.A * m) i hN (Nat.isCoprime_iff_coprime.2 hi) hi1
  refine ⟨GlobalTheory.LevelTwist.twist I g ((GlobalTheory.SimAlg.sim_group E H Dw hpq).1 g), ?_, fun a => ?_, fun a ha => ?_⟩
  · rw [GlobalTheory.LevelTwist.twist_ζ, GlobalTheory.LevelTwist.zeta_zpow_congr I hN hg, zpow_natCast, hiz']
  · exact GlobalTheory.LevelTwist.ev_congr I l.A_pos (hgA a)
  · refine GlobalTheory.LevelTwist.ev_congr I hM ?_
    obtain ⟨b, hb⟩ := exists_smul_of_mem_of_coprime l.coprime l.prod (hgM a)
      (Submodule.sub_mem _ (GlobalTheory.LevelTwist.map_mem_smul_top _ _ ha) ha)
    exact ⟨b, hb.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
end GlobalTheory.LocM.RootsPrescribe
