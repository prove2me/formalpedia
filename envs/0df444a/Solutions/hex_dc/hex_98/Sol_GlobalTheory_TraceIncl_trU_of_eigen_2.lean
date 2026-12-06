-- Prove2me | solution 2 for GlobalTheory.TraceIncl.trU_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:24:41.066535+00:00
-- url     : https://prove2.me/submissions/d56e5c32-cb81-4833-8249-6bf29ea828fa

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
import Theorems.hex_9d.hex_4e.Thm_GlobalTheory_TraceIncl_trU_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
variable {K G M : Type} [Field K] [NumberField K] [Group G] [Fintype G] [AddCommGroup M] [Module K M]
  (r : Representation K G M) (U : Subgroup G) (ψ : U →* Kˣ)
namespace GlobalTheory.TraceIncl
theorem _root_.solution {f : M} (hf : ∀ u : U, r u f = ((ψ u : Kˣ) : K) • f) : trU r U ψ f = (Nat.card U : K) • f := by
  classical
  have : ∀ g, invChar U ψ g • r g f = if g ∈ U then f else 0 := fun g => by
    unfold invChar
    split_ifs with hg
    · rw [hf ⟨g, hg⟩, smul_smul, Units.inv_mul, one_smul]
    · rw [zero_smul]
  rw [trU_apply, Finset.sum_congr rfl fun g _ => this g, ← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
end GlobalTheory.TraceIncl
