-- Prove2me | solution 2 for MohP3.HilbertBurch.phiMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:32.402616+00:00
-- url     : https://prove2.me/submissions/df6f2d0e-5cca-4f1a-9f13-15eec6aab044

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
  rfl
