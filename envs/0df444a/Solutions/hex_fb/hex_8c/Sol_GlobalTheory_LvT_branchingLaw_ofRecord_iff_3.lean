-- Prove2me | solution 3 for GlobalTheory.LvT.branchingLaw_ofRecord_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:12:36.404487+00:00
-- url     : https://prove2.me/submissions/1c4cf5df-9ee9-48a3-96f9-199cc3b3a0d8

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}
theorem solution (P : Formalism.MainNotions.product_first_zeroth_parts.Pend D u) : ArchimedeanSignatureMatching (Pend.ofRecord P) ↔ Formalism.MainNotions.product_first_zeroth_parts.ArchimedeanSignatureMatching P := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold ArchimedeanSignatureMatching; try unfold Pend.ofRecord; try unfold Formalism.MainNotions.product_first_zeroth_parts.ArchimedeanSignatureMatching; first | tauto | simp_all | grind | aesop)
