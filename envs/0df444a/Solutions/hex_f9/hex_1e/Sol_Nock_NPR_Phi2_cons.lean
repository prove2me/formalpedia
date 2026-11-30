-- Prove2me | solution 1 for Nock.NPR.Phi2_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:31:31.393612+00:00
-- url     : https://prove2.me/submissions/8ca1c343-f377-42e7-b45a-0b6431b582ef

module
public import Definitions.hex_fd.hex_ff.Def_LeanPool_PureNock_Dyck
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.FieldSimp
public import Definitions.hex_f2.hex_4f.Def_LeanPool_PureNock_NPR
public import Theorems.hex_ba.hex_d3.Thm_Nock_NPR_listPoly_nil
public import Theorems.hex_9a.hex_0a.Thm_Nock_NPR_listPoly_append
public import Theorems.hex_91.hex_25.Thm_Nock_NPR_leafF_length
public import Theorems.hex_67.hex_5a.Thm_P2M_Nock_NPR___fst_7ffdc8e8ea0e
public import Theorems.hex_a5.hex_54.Thm_P2M_Nock_NPR___snd_fst_ac932a0e2667
public import Theorems.hex_d5.hex_33.Thm_P2M_Nock_NPR___snd_snd_5ccfc40ae445
public import Theorems.hex_3b.hex_e5.Thm_Nock_NPR_leafF_cell
attribute [local simp] Nock.NPR.listPoly_nil
attribute [local simp] Nock.NPR.leafF_length
attribute [local simp] Nock.NPR.Φ_fst
attribute [local simp] Nock.NPR.Φ_snd_fst
attribute [local simp] Nock.NPR.Φ_snd_snd
attribute [local simp] Nock.NPR.leafF_cell

set_option autoImplicit true
@[expose] public section
public section
open Polynomial
open Nock
open Nock.NPR
variable {K : Type*} [Field K]
namespace Nock.NPR
theorem _root_.solution (l r : Noun) :
    (Φ (K := K) (Noun.cell l r)).2.1 = (Φ l).2.1 + X ^ l.leaves * (Φ r).2.1 := by
  simp only [Φ_snd_fst, leafF_cell, listPoly_append, leafF_length]
end Nock.NPR
