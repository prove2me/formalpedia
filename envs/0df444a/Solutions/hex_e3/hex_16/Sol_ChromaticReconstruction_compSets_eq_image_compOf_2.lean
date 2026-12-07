-- Prove2me | solution 2 for ChromaticReconstruction.compSets_eq_image_compOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:11.014717+00:00
-- url     : https://prove2.me/submissions/548eb793-4b77-430b-b4a7-a6096a80e121

import Definitions.hex_ba.hex_e4.Def_RequestProject_CompStructure
import Definitions.hex_8b.hex_a9.Def_RequestProject_Forest
set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
variable {V : Type*} [Fintype V]
theorem solution (A : Set (Sym2 V)) : compSets A = univ.image (compOf A) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
