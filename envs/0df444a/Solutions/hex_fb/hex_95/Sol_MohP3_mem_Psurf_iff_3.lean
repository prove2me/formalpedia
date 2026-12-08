-- Prove2me | solution 3 for MohP3.mem_Psurf_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:48.829012+00:00
-- url     : https://prove2.me/submissions/41bde7d6-23a5-462d-9dab-3ec5cba0341b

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Psurf; try unfold sigma; first | tauto | simp_all | grind | aesop)
