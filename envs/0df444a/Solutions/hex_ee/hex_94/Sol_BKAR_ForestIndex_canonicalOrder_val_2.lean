-- Prove2me | solution 2 for BKAR.ForestIndex.canonicalOrder_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.337088+00:00
-- url     : https://prove2.me/submissions/af5960d1-3643-4177-851b-5746458adeac

import Mathlib
import Definitions.hex_73.hex_1a.Def_BKAR_OrderedAssembly_AllBranchesFiberBridge
import Definitions.hex_30.hex_83.Def_BKAR_OrderedAssembly_CanonicalForestBridge
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.ForestIndex
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution (I : ForestIndex V) :
    I.canonicalOrder.val = I.edges.toList := by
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
  | (try unfold I.canonicalOrder.val; try unfold I.edges.toList; first | rfl | simp_all | ring | omega | grind | aesop)
