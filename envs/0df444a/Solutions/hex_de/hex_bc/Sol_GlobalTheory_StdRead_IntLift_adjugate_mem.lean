-- Prove2me | solution 1 for GlobalTheory.StdRead.IntLift.adjugate_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:50:15.432988+00:00
-- url     : https://prove2.me/submissions/86eb2a19-c7f7-467a-aac1-015286537c75

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_a7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralActionUnitCharacterEigen
import Definitions.hex_fe.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLiftIdempotentForm
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitaryLiftIdempotentPart
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_44.hex_82.Thm_GlobalTheory_UnitaryMove_blockUnit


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
open GlobalTheory GlobalTheory.StdRead GlobalTheory.StdRead.IntLift
open GlobalTheory.BotClassDict (finQ)
open GlobalTheory.UnitaryMove (ct blockUnit)
namespace GlobalTheory.StdRead.IntLift
theorem _root_.solution {A : Type} [CommRing A] (O : Subring A) {n : ℕ} (N : Matrix (Fin n) (Fin n) A)
    (hN : ∀ i j, N i j ∈ O) (i j : Fin n) : N.adjugate i j ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have e : N = O.subtype.mapMatrix M := rfl
  rw [e, ← RingHom.map_adjugate]
  exact (M.adjugate i j).2
end GlobalTheory.StdRead.IntLift
