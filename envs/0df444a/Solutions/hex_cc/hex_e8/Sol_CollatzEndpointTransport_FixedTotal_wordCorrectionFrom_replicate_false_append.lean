-- Prove2me | solution 1 for CollatzEndpointTransport.FixedTotal.wordCorrectionFrom_replicate_false_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T08:28:09.037701+00:00
-- url     : https://prove2.me/submissions/55b10d80-3f3a-4502-a2e7-a31cee852905

import Definitions.hex_28.hex_27.Def_CollatzEndpointTransport_Common_TerrasIntegerAffine
import Definitions.hex_13.hex_b0.Def_CollatzEndpointTransport_Linear_FixedTotalComposition
import Mathlib.Data.List.OfFn
import Definitions.hex_dc.hex_70.Def_CollatzEndpointTransport_Linear_FixedTotalWordCorrection
import Theorems.hex_2c.hex_a1.Thm_CollatzEndpointTransport_FixedTotal_wordCorrectionFrom_nil
import Theorems.hex_90.hex_57.Thm_CollatzEndpointTransport_FixedTotal_wordCorrectionFrom_cons
import Theorems.hex_a4.hex_f3.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_cons
import Theorems.hex_e4.hex_d7.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_nil
import Theorems.hex_46.hex_8d.Thm_CollatzEndpointTransport_Terras_integerCorrection_zero
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_nil
attribute [local simp] CollatzEndpointTransport.Terras.integerCorrection_zero


attribute [local simp] CollatzEndpointTransport.FixedTotal.wordCorrectionFrom_nil

set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
namespace CollatzEndpointTransport.FixedTotal
theorem _root_.solution
    (i c r : ℕ) (ys : List Bool) :
    wordCorrectionFrom i c (List.replicate r false ++ ys) =
      wordCorrectionFrom (i + r) c ys := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
      rw [List.replicate_succ, List.cons_append, wordCorrectionFrom_cons]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
end CollatzEndpointTransport.FixedTotal
