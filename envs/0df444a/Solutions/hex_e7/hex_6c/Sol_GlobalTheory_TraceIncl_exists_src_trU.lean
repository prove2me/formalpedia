-- Prove2me | solution 1 for GlobalTheory.TraceIncl.exists_src_trU
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:06:33.309239+00:00
-- url     : https://prove2.me/submissions/5715d5ad-eaa3-4451-9b39-9b8bfb847b5e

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
import Theorems.hex_2a.hex_7b.Thm_GlobalTheory_TraceIncl_invChar_int
import Theorems.hex_19.hex_1b.Thm_GlobalTheory_TraceIncl_mem_lvlNab
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_TraceIncl_mem_range_srcForm
import Theorems.hex_9d.hex_4e.Thm_GlobalTheory_TraceIncl_trU_apply
import Theorems.hex_6c.hex_9a.Thm_GlobalTheory_TraceIncl_trU_eigen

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
variable (i : Fin D.R.m) (t : T0) (U : Subgroup G) (ψ : U →* D.what₂.LLˣ)
theorem solution (h : (A.MtCSD i t).ActGood (A.leftGroupActionLift i t)) {f : (A.MtCSD i t).Forms}
    (hf : ∀ c, (f : (A.MtCSD i t).Cl → (A.MtCSD i t).V) c ∈ (A.MtCSD i t).Nab c) :
    ∃ y ∈ (A.MtCSD i t).lvlNab (A.leftGroupActionLift i t) U ψ, srcForm A i t U ψ y = trU (A.leftGroupActionLift i t) U ψ f := by
  obtain ⟨y, hy⟩ := (mem_range_srcForm i t U ψ _).2 (trU_eigen (A.leftGroupActionLift i t) U ψ f)
  refine ⟨y, (mem_lvlNab i t U ψ y).2 fun c => ?_, hy⟩
  rw [hy, trU_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
  refine Submodule.sum_mem _ fun g _ => ?_
  obtain ⟨a, ha⟩ := invChar_int U ψ g
  have h2 := Submodule.smul_mem _ a (h.nab_stable g f hf c)
  rwa [← algebraMap_smul D.what₂.LL a, show algebraMap _ D.what₂.LL a = _ from ha] at h2
