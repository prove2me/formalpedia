-- Prove2me | solution 2 for GlobalTheory.Mem.nonempty_locStage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:35:13.834141+00:00
-- url     : https://prove2.me/submissions/a22cce05-d080-45e6-ba64-3507218a72cc

import Mathlib
import Definitions.hex_b3.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRealPD
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_dd.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinfStatement
import Definitions.hex_d6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalStageNonempty
import Theorems.hex_cf.hex_be.Thm_GlobalTheory_T_exists_local_prime_ainf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution : Nonempty GlobalTheory.Mem.LocStage := by
  classical
  have h := GlobalTheory.T.exists_local_prime_ainf
  choose P AI hT using h
  exact ⟨{ loc := fun l _ => P l, locA := fun l _ => AI l, locT := fun l _ => (hT l).some }⟩
end GlobalTheory.Mem
