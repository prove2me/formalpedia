-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.cayleyRightRegularRepresentation_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.189224+00:00
-- url     : https://prove2.me/submissions/c0d9dcf4-8211-4d7d-8ee1-7c0934fd051b

import Definitions.hex_44.hex_ff.Def_QEC_Coding_ExpanderCodes_SmallSetExpansionSpectrum
import Definitions.hex_9c.hex_f4.Def_QEC_Coding_ExpanderCodes_TannerGraphExpansion
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic
import Definitions.hex_33.hex_2a.Def_QEC_Coding_ExpanderCodes_CayleySpectrum
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
universe v
variable {G W : Type v}
  [Group G] [Fintype G] [Fintype W]
  [DecidableEq G]
theorem solution
    (s g : G) (f : G → ℂ) :
    cayleyRightRegularRepresentation s f g = f (g * s) := by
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
  | (try unfold cayleyRightRegularRepresentation; first | rfl | simp_all | ring | omega | grind | aesop)
