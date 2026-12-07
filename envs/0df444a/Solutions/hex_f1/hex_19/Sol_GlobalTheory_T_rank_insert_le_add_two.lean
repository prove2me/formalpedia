-- Prove2me | solution 1 for GlobalTheory.T.rank_insert_le_add_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:16:28.509486+00:00
-- url     : https://prove2.me/submissions/b1d21041-e06f-4013-b125-0aa6fb974c3f

import Mathlib
import Definitions.hex_ef.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankInsertLeAddTwo
import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_ac.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankInsertLeAddTwoStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_db.hex_11.Thm_GlobalTheory_StdPairLoc_insS_rank_le
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [Field R] {a b : ℕ} (Y : Matrix (Fin b) (Fin (a + b)) R) (r : Fin (a + (b + 2)) → R) (c : Fin b → R) (x : R),
    (insS Y r c x).rank ≤ Y.rank + 2 := by
  first | exact @GlobalTheory.StdPairLoc.insS_rank_le | exact GlobalTheory.StdPairLoc.insS_rank_le | (intros; apply GlobalTheory.StdPairLoc.insS_rank_le <;> assumption)
end _root_.GlobalTheory.T
