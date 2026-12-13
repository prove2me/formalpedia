-- Prove2me | solution 2 for QEC.Distillation.DependentBatch.transposeRouting_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.618066+00:00
-- url     : https://prove2.me/submissions/2f867a91-9cbd-4293-98a7-b903f824876c

import Mathlib
import Definitions.hex_1b.hex_7b.Def_QEC_Distillation_Core_Overhead
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.DependentBatch
open Semantics
open scoped BigOperators
universe u v
theorem solution {n k : Nat}
    (parent : Fin n) (port : Fin k) :
    transposeRouting n k (parent, port) = (port, parent) := by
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
  | (try unfold transposeRouting; try unfold parent; try unfold port; first | rfl | simp_all | ring | omega | grind | aesop)
