-- Prove2me | solution 1 for GlobalTheory.StdRead.CharVal.idem_hat_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:45:00.103489+00:00
-- url     : https://prove2.me/submissions/943d5d68-5219-4f61-8343-fa75a7347b63

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_9a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorFixesCosetVector
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Definitions.hex_d2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemHatMul
import Definitions.hex_a7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralActionUnitCharacterEigen
import Theorems.hex_a4.hex_c2.Thm_GlobalTheory_StdRead_CharVal_hat_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_e2.hex_3d.Thm_GlobalTheory_FunObj_SqNum_mem_hatId_top
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
noncomputable section
open GlobalTheory GlobalTheory.StdRead GlobalTheory.StdRead.CharVal
open GlobalTheory.BotClassDict (finQ)
variable {D : D7}
namespace GlobalTheory.StdRead.CharVal
theorem _root_.solution {ι : Type} (S : Finset ι) (I : ι → Ideal (𝓞 D.host.E)) {x : Formalism.MainNotions.StandardLatticesGL3.AE D} (hO : x ∈ OhE D)
    (hxx : x * x = x) (hx : ∀ i ∈ S, x ∈ hatId D (I i)) : x ∈ hatId D (∏ i ∈ S, I i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top]; exact GlobalTheory.FunObj.SqNum.mem_hatId_top hO
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← hxx]
    exact hat_mul (hx a (Finset.mem_insert_self a s)) (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))
end GlobalTheory.StdRead.CharVal
