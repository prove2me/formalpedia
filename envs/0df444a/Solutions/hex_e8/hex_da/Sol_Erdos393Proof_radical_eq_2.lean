-- Prove2me | solution 2 for Erdos393Proof.radical_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:48.360499+00:00
-- url     : https://prove2.me/submissions/945d3072-3081-4cdb-8a14-749ff9f57691

module
public import Mathlib
public import Definitions.hex_2a.hex_14.Def_Erdos393Palomar_Solution
set_option autoImplicit true
@[expose] public section
public section
open Filter Asymptotics
open scoped Nat
open Erdos393Proof
open ABC Polynomial
theorem solution (n : ℕ) : radical n = ∏ p ∈ n.primeFactors, p := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold radical; try unfold n.primeFactors; first | rfl | omega | ring | norm_num | simp_all | grind)
