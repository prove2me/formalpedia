-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.VacuumBlock.psi_eq_psiV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:20:35.45457+00:00
-- url     : https://prove2.me/submissions/1dfa2b31-3661-496c-ad95-cf2e69151868

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosHomApply
import Definitions.hex_f6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAdaptedDecomp
import Definitions.hex_8f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensAddRight
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensAdapted
import Definitions.hex_00.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotProductSplitBlocks
import Definitions.hex_fe.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrLocalOfActs
import Definitions.hex_e4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatPosIndicatorMemSB
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDarbouxReordering
import Theorems.hex_fd.hex_43.Thm_GlobalTheory_SchrLoc_eq_atPlace_of_at
import Theorems.hex_72.hex_13.Thm_GlobalTheory_VacAny_eq_atPlace_of_at
import Theorems.hex_03.hex_59.Thm_GlobalTheory_VacAny_psiV_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv GlobalTheory.ThK.AdaptEv.VacuumBlock
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.AdaptEv.VacuumBlock
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (v : Pl F) {z : AF F} (hz : At (evFin F v) z) :
    ψ z = GlobalTheory.VacAny.psiV ψ v (evFin F v z) := by
  rw [GlobalTheory.VacAny.psiV_apply, ← GlobalTheory.SchrLoc.eq_atPlace_of_at hz]
end GlobalTheory.ThK.AdaptEv.VacuumBlock
