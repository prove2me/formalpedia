-- Prove2me | solution 3 for MohP3.HilbertBurch.phiMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:30:56.910238+00:00
-- url     : https://prove2.me/submissions/016ed427-b121-4185-9ccb-58a1eaf63695

module
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
public import Mathlib
public import Definitions.hex_0f.hex_db.Def_MohP3_HilbertBurch
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open MohP3 MohP3.HilbertBurch
open Matrix
open MvPolynomial
variable {A : Type*} [CommRing A]
variable (k : Type*) [Field k] [CharZero k]
omit [CharZero k]
theorem solution (v : Fin 3 → S k) : phiMap k v = phi (X 0) (X 1) (X 2) *ᵥ v := by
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
  | (try unfold phiMap; try unfold phi; first | rfl | simp_all | ring | omega | grind | aesop)
