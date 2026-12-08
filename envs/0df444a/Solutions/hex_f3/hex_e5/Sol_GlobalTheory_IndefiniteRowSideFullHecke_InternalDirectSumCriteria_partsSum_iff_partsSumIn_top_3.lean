-- Prove2me | solution 3 for GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_iff_partsSumIn_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:52:26.863974+00:00
-- url     : https://prove2.me/submissions/c5a0fc64-fd26-4952-8725-524150bd9cc4

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v
theorem solution (R : Ranks) {FT : Type u} (M : ℕ → Type v)
    [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)] (part : ∀ j, FT → Submodule ℂ (M j)) :
    PartsSum R M part ↔ PartsSumIn R M (fun _ => ⊤) part := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold PartsSum; try unfold part; try unfold PartsSumIn; first | rfl | simp_all | ring | omega | grind | aesop)
