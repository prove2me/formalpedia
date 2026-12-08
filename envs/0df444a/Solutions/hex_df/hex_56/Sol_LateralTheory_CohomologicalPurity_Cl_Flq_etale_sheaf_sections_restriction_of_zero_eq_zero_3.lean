-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.Cl.Flq.etale_sheaf_sections_restriction_of_zero_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:45:57.044973+00:00
-- url     : https://prove2.me/submissions/13ec2bbd-163d-4e13-8856-34972a362fa8

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6b.hex_8d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTopPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq
theorem solution {R : Type} [CommRing R] {F : Shv R} {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
    Sec.res f (0 : Sec F Z) = 0 := by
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
  | (try unfold Sec; first | rfl | simp_all | ring | omega | grind | aesop)
