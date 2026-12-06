-- Prove2me | solution 1 for GlobalTheory.TraceIncl.HidaSetting.theta_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:27:29.33056+00:00
-- url     : https://prove2.me/submissions/9f664dc3-9b21-450e-ab07-e36877bc2580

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
import Theorems.hex_8b.hex_80.Thm_GlobalTheory_LevelCharOrder_levEnv_chi_isOfFinOrder
import Theorems.hex_82.hex_bf.Thm_GlobalTheory_T_thetaKernelFiniteAdelic_laws
import Theorems.hex_64.hex_95.Thm_GlobalTheory_TraceIncl_HidaSetting_adForm_theta_trU
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_TraceIncl_LatSys_avg_mem
import Theorems.hex_9d.hex_35.Thm_GlobalTheory_TraceIncl_clSum_avgForm
import Theorems.hex_ec.hex_df.Thm_GlobalTheory_TraceIncl_exists_fin
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_TraceIncl_exists_latSys
import Theorems.hex_e7.hex_6c.Thm_GlobalTheory_TraceIncl_exists_src_trU
import Theorems.hex_53.hex_d7.Thm_GlobalTheory_TraceIncl_kernelLaws
import Theorems.hex_19.hex_1b.Thm_GlobalTheory_TraceIncl_mem_lvlNab
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_TraceIncl_mem_range_srcForm
import Theorems.hex_a6.hex_b7.Thm_GlobalTheory_TraceIncl_srcForm_injective
import Theorems.hex_e6.hex_2b.Thm_GlobalTheory_TraceIncl_sum_avgForm
import Theorems.hex_dc.hex_98.Thm_GlobalTheory_TraceIncl_trU_of_eigen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
namespace GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Lattices
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m} {t : T0}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
namespace HidaSetting
variable (h : HidaSetting R i t)
include h
theorem kern_fin {g : GA D (Vc D i)} (hg : g ∈ GfC (Vc D i)) (w : (R.cV i).W) (v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ) :
    kern R i t (fin _ g) w v = singleSeries R i (R.ωP i t) (R.vP i t) g w v := by
  have e := (GlobalTheory.T.thetaKernelFiniteAdelic_laws R i t h.models.inf h.models.cV h.thP.ωP h.thP.pt_theta h.thP.ioP h.typ).1 g
  refine (congrFun (LinearMap.congr_fun e w) v).trans ?_
  exact congrArg (fun w' => singleSeries R i (R.ωP i t) (R.vP i t) g w' v)
    (LinearMap.congr_fun ((h.models.cV i).1 _ (inv_mem hg)) w)
end HidaSetting
end Lattices
end GlobalTheory.TraceIncl
end
end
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
theorem solution {θ} (hθ : OnTies.IsClassSum R i t U ψ ph θ) {y : Fin (srcDim A i t U ψ) → D.what₂.LL}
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
