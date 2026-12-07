-- Prove2me | solution 2 for MohP3.mem_Psurf_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:48.92947+00:00
-- url     : https://prove2.me/submissions/084e6eaa-daca-4e83-9d97-66e4d55a6092

module
public import Definitions.hex_3f.hex_86.Def_MohP3_Global
public import Definitions.hex_a8.hex_f0.Def_MohP3_Ara
public import Definitions.hex_e7.hex_9f.Def_MohP3_Height
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
theorem solution {g : R} : g ∈ Psurf ↔ sigma g = 0 := by 
  exact Iff.rfl
