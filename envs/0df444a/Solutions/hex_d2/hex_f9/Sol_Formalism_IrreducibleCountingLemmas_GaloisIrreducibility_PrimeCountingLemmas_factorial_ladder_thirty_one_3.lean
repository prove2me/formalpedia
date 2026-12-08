-- Prove2me | solution 3 for Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.PrimeCountingLemmas.factorial_ladder_thirty_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:30.049469+00:00
-- url     : https://prove2.me/submissions/5f89edbf-a071-407e-ad81-5c1a3becfcf6

import Mathlib
import Definitions.hex_48.hex_7c.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisIrreducibility
import Definitions.hex_3e.hex_b1.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRPrimeRecipSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Nat
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
open Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.PrimeCountingLemmas
theorem solution : ladder 1000000000 (Nat.factorial 31) 31 1024 60 196 = true := by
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
  | (try unfold ladder; try unfold Nat.factorial; try unfold true; first | rfl | simp_all | ring | omega | grind | aesop)
