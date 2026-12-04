-- Prove2me | solution 1 for GlobalTheory.TraceIncl.mem_range_srcForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:43:03.400082+00:00
-- url     : https://prove2.me/submissions/725c7f24-5378-4228-942f-1f73923e27c2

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
import Theorems.hex_ec.hex_74.Thm_Formalism_L2_DIV_CSD_I_injective
import Theorems.hex_75.hex_80.Thm_Formalism_L2_DIV_action_matrix_spec
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_7c.hex_fd.Thm_Formalism_L2_DIV_level_part_spec
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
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
variable (i : Fin D.R.m) (t : T0) (U : Subgroup G) (ψ : U →* D.what₂.LLˣ)
namespace GlobalTheory.TraceIncl
theorem _root_.solution (f : (A.MtCSD i t).Forms) :
    f ∈ LinearMap.range (srcForm A i t U ψ) ↔ ∀ u : U, A.leftGroupActionLift i t u f = ((ψ u : D.what₂.LLˣ) : D.what₂.LL) • f := by
  obtain ⟨x, rfl⟩ := (A.MtCSD i t).basis.equivFun.symm.surjective f
  have h1 : LinearMap.range ((A.MtCSD i t).lvlE (A.leftGroupActionLift i t) U ψ).mulVecLin = (A.MtCSD i t).lvlPart (A.leftGroupActionLift i t) U ψ :=
    (image_idempotent_spec _ _ _).2.trans (level_part_spec _ _ _ _ U ψ)
  have h2 : (A.MtCSD i t).basis.equivFun.symm x ∈ LinearMap.range (srcForm A i t U ψ) ↔
      x ∈ (A.MtCSD i t).lvlPart (A.leftGroupActionLift i t) U ψ := by
    rw [← h1]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, (A.MtCSD i t).basis.equivFun.symm.injective hy⟩,
      fun ⟨y, hy⟩ => ⟨y, congrArg (A.MtCSD i t).basis.equivFun.symm hy⟩⟩
  rw [h2]
  refine forall_congr' fun u => ?_
  rw [← (A.MtCSD i t).I_injective.eq_iff, action_matrix_spec, map_smul, Subtype.ext_iff]
  rfl
end GlobalTheory.TraceIncl
