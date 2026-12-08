-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.lpsOriginalSpecialFibreFrobenius_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:15.891495+00:00
-- url     : https://prove2.me/submissions/0f9676bd-0421-4b9c-b06c-38add0e0790d

import Definitions.hex_a7.hex_d9.Def_QEC_Coding_AlgebraicGeometry_Schemes_AbsoluteFrobenius
import Definitions.hex_fc.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerProperModel
import Definitions.hex_0a.hex_71.Def_QEC_Coding_ExpanderCodes_LPSOriginalSpecialFibreFrobenius
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
open QEC.Coding.AlgebraicGeometry.SchemeFrobenius
variable (p : ℕ) [Fact p.Prime] (N : ℕ) (hN : 0<N)
theorem solution (x : lpsOriginalSpecialFibre p N hN) :
    lpsOriginalSpecialFibreFrobenius p N hN x = x := by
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
  | (try unfold lpsOriginalSpecialFibreFrobenius; first | rfl | simp_all | ring | omega | grind | aesop)
