-- Prove2me | solution 1 for GlobalTheory.Mem.nonempty_locStage
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:30:04.4699+00:00
-- url     : https://prove2.me/submissions/88d59cfc-eb7d-4687-b2d8-cffeca50bfe4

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
theorem solution : Nonempty GlobalTheory.Mem.LocStage := by
  classical
  have h := GlobalTheory.T.exists_local_prime_ainf
  choose P AI hT using h
  exact ⟨{ loc := fun l _ => P l, locA := fun l _ => AI l, locT := fun l _ => (hT l).some }⟩
