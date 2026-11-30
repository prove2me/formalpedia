-- Prove2me | solution 1 for LateralTheory.E.LeafKunEmptyPf.H_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:06:04.951771+00:00
-- url     : https://prove2.me/submissions/8cd6d3c5-c0b8-443f-937e-d15023e7372f

import Definitions.hex_0f.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunGlobalCut
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Theorems.hex_c2.hex_11.Thm_LateralTheory_E_LeafKunEmptyPf_chains_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafKunEmptyPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafKunEmptyPf
theorem _root_.solution (Z : Scheme.{0}) [IsEmpty Z] (F : Shv R) (n : ℤ) : Subsingleton (H R (sch.obj Z) F n) := by
  constructor; intro x y
  obtain ⟨a, rfl⟩ := CohomologyClass.mk_surjective x
  obtain ⟨b, rfl⟩ := CohomologyClass.mk_surjective y
  congr 1
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  exact (chains_zero (R := R) Z p).eq_of_src _ _
end LateralTheory.E.LeafKunEmptyPf
