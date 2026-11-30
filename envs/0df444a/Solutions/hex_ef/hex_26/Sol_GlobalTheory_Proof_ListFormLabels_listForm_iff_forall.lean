-- Prove2me | solution 1 for GlobalTheory.Proof.ListFormLabels.listForm_iff_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:30:19.86628+00:00
-- url     : https://prove2.me/submissions/9b573d3b-401c-478d-80d8-d1c7d4253955

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ListFormLabels
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal
namespace GlobalTheory.Proof.ListFormLabels
theorem _root_.solution (D : D7) : Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D ↔ ∀ σ k v, ListFormAt D σ k v := Iff.rfl
end GlobalTheory.Proof.ListFormLabels
