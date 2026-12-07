-- Prove2me | solution 2 for GlobalTheory.TraceIncl.HidaSetting.theta_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:45.894325+00:00
-- url     : https://prove2.me/submissions/672c7a69-9ccf-43ac-b845-59c753d773ca

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InjAndRatOfLi
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralEqSumOfSurjective
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueCharIsOfFinOrder
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlDetEqOneOfMemUnip
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKernelFiniteAdelicLawsStatement
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Theorems.hex_dc.hex_98.Thm_GlobalTheory_TraceIncl_trU_of_eigen
import Theorems.hex_e6.hex_2b.Thm_GlobalTheory_TraceIncl_sum_avgForm
import Theorems.hex_a6.hex_b7.Thm_GlobalTheory_TraceIncl_srcForm_injective
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_TraceIncl_mem_range_srcForm
import Theorems.hex_19.hex_1b.Thm_GlobalTheory_TraceIncl_mem_lvlNab
import Theorems.hex_e7.hex_6c.Thm_GlobalTheory_TraceIncl_exists_src_trU
import Theorems.hex_53.hex_d7.Thm_GlobalTheory_TraceIncl_kernelLaws
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_TraceIncl_exists_latSys
import Theorems.hex_ec.hex_df.Thm_GlobalTheory_TraceIncl_exists_fin
import Theorems.hex_64.hex_95.Thm_GlobalTheory_TraceIncl_HidaSetting_adForm_theta_trU
import Theorems.hex_3e.hex_d3.Thm_GlobalTheory_TraceIncl_HidaSetting_kern_fin
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_8b.hex_80.Thm_GlobalTheory_LevelCharOrder_levEnv_chi_isOfFinOrder
import Theorems.hex_40.hex_ef.Thm_GlobalTheory_LevelForms_avg_mem
import Theorems.hex_7b.hex_97.Thm_GlobalTheory_TraceIncl_KernLaws_kern_fin
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_TraceIncl_LatSys_avg_mem
import Theorems.hex_9d.hex_35.Thm_GlobalTheory_TraceIncl_clSum_avgForm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
open GlobalTheory GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m} {t : T0}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
open GlobalTheory.TraceIncl.HidaSetting
variable (h : HidaSetting R i t)
include h
namespace GlobalTheory.TraceIncl.HidaSetting
theorem _root_.solution {θ} (hθ : OnTies.IsClassSum R i t U ψ ph θ) {y : Fin (srcDim A i t U ψ) → D.what₂.LL}
    (hy : y ∈ (A.MtCSD i t).lvlNab (A.leftGroupActionLift i t) U ψ) :
    θ y ∈ Submodule.span D.what₂.LL (thetaTuple R i U ψ ph t : Set (Fin (R.nW i) → D.what₂.LL)) := by
  rcases subsingleton_or_nontrivial (Fin (R.nW i) → D.what₂.LL) with hs | hs
  · exact Subsingleton.elim 0 (θ y) ▸ Submodule.zero_mem _
  obtain ⟨gramR, c0R, c0L, hT⟩ := h.tie
  obtain ⟨e, r, h1, hL⟩ := exists_latSys (i := i) (t := t) h.lev hT
  have hf := (mem_lvlNab i t U ψ y).1 hy
  choose z hz ez using fun c => exists_src_trU i t U ψ h.act (hL.avg_mem (GlobalTheory.LevelCharOrder.levEnv_chi_isOfFinOrder _ _ _) (hf c))
  have hmem : ∀ c, θ (z c) ∈ thetaTuple R i U ψ ph t := fun c => by
    obtain ⟨g, hg, eg⟩ := exists_fin (Vc D i) ((presV R i t).y c)
    refine Submodule.subset_span ⟨g, hg, _, ⟨gramR, c0R, c0L, hT, e _, ?_, (h1 ((srcForm A i t U ψ y : _ → _) c))⟩, fun v => ?_⟩
    · rw [eg]
      exact (hL.nab c).ge (hf c)
    · refine (h.adForm_theta_trU hθ (ez c) v).trans (congrArg (fun F => ph • levelTrace R i U ψ F) ?_)
      refine (congrFun (clSum_avgForm (presV R i t) (kernelLaws h.models h.thP h.typ) c _) v).trans ?_
      exact (congrArg (fun g' => kern R i t g' _ v) eg.symm).trans (h.kern_fin hg _ v)
  have hsum : (Nat.card U : D.what₂.LL) • y = ∑ c, (Fintype.card ((A.MtCSD i t).Gam c) : D.what₂.LL)⁻¹ • z c := by
    apply srcForm_injective i t U ψ
    rw [map_smul, ← trU_of_eigen _ U ψ ((mem_range_srcForm i t U ψ _).1 ⟨y, rfl⟩), map_sum]
    conv_lhs => rw [← sum_avgForm _ (srcForm A i t U ψ y), map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, map_smul, ez]
  rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 Nat.card_pos.ne' : (Nat.card U : D.what₂.LL) ≠ 0), ← map_smul, hsum, map_sum]
  exact Submodule.sum_mem _ fun c _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem c))
end GlobalTheory.TraceIncl.HidaSetting
