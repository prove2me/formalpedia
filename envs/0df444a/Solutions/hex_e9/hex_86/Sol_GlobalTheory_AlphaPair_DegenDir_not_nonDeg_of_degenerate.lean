-- Prove2me | solution 1 for GlobalTheory.AlphaPair.DegenDir.not_nonDeg_of_degenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:37.802135+00:00
-- url     : https://prove2.me/submissions/a3d50b11-e828-4c26-97ed-0fa510ff6263

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddPCvOfAddMod
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxesStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvPFirstOrderOfEqOne
import Definitions.hex_e3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirection
import Theorems.hex_8d.hex_92.Thm_GlobalTheory_AlphaPair_DegenDir_cv_nil
import Theorems.hex_41.hex_49.Thm_GlobalTheory_AlphaPair_DegenDir_cv_sq_zero
import Theorems.hex_b4.hex_cb.Thm_GlobalTheory_AlphaPair_DegenDir_cubWeil_one
import Theorems.hex_46.hex_03.Thm_GlobalTheory_AlphaPair_IsAlpha_pow_eq_one
import Theorems.hex_7e.hex_7d.Thm_GlobalTheory_AlphaPair_formalAdd_cv_of_addMod
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_32.hex_95.Thm_GlobalTheory_UU_CubWeil_pow_eq_one
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_d1.hex_ab.Thm_GlobalTheory_evBasic_map_nEval
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.DegenDir
namespace GlobalTheory.AlphaPair.DegenDir
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (S : Scheme.{0}) (s : Sp Ω ⟶ S) (G : Over S) [GrpObj G] [IsCommMonObj G] (L : RigLB G) (c : CubicalStr G L) (d : ℕ) (F : Fin d → PS Ω 2 d) (ph1 ph2 : PS Ω 3 d) (P : PtFam s G d), (∀ j, MvPowerSeries.constantCoeff (F j) = 0) → ev (n := 2) ![0, pt Ω d 0, pt Ω d 1] ph1 = 1 → ev (n := 2) ![pt Ω d 0, 0, pt Ω d 1] ph1 = 1 → ev (n := 2) ![0, pt Ω d 0, pt Ω d 1] ph2 = 1 → IsPtLaw s G F P → IsPtUniv s G P → IsPtCube s G c F ph1 ph2 P → Degenerate p F ph2 → ¬ NonDeg p s G c := by
  intro Ω _ p _ _ S s G _ _ L c d F ph1 ph2 P hF h₁ h₂ h₃ hL hU hC ⟨ga, hc, ⟨i, hi⟩, hadd, f, hf⟩ hN
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hα : IsAlpha p s G fun A _ _ a => P A (cv ga a) := by
    refine ⟨fun A B _ _ _ _ φ a ha => ?_, fun A _ _ a a' ha ha' => ?_⟩
    · beta_reduce
      rw [← hL.1 A B φ _ (cv_nil hc ⟨p, ha⟩)]
      congr 1
      funext j
      exact (evBasic_map_nEval φ (ga j : MvPowerSeries Unit Ω) _ fun _ => ⟨p, ha⟩).symm
    · beta_reduce
      rw [← formalAdd_cv_of_addMod Ω p d F ga hc hadd A a a' ha ha', hL.2.2 A _ _ (cv_nil hc ⟨p, ha⟩) (cv_nil hc ⟨p, ha'⟩)]
  have h := hN _ hα fun A _ _ π hπ e he z hz hzp => by
    obtain ⟨b, hb, rfl⟩ := (hU A π hπ).2 z hz
    have hx := hα.pow_eq_one (by omega) (pow_eq_zero_of_le hp he)
    beta_reduce at hx ⊢
    rw [cv_sq_zero hc he] at hx ⊢
    exact cubWeil_one hF h₁ h₂ h₃ hL hU hC hf π hπ he hb hx hzp
  have he : (DualNumber.eps : DualNumber Ω) ^ 2 = 0 := by rw [pow_two, DualNumber.eps_mul_eps]
  have hk : IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom Ω Ω Ω)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx', hy']
  have h0 := (hU (DualNumber Ω) _ hk).1 _ (cv_nil hc ⟨2, he⟩) h
  rw [cv_sq_zero hc he] at h0
  exact hi (by simpa using congrArg TrivSqZeroExt.snd (congrFun h0 i))
end GlobalTheory.AlphaPair.DegenDir
