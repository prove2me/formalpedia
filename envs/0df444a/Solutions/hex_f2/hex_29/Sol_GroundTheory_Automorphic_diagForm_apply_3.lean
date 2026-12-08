-- Prove2me | solution 3 for GroundTheory.Automorphic.diagForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:21.115496+00:00
-- url     : https://prove2.me/submissions/f81d3bb9-e084-4b2d-bb36-c0ea53e5ec49

import Mathlib
import Definitions.hex_b1.hex_51.Def_GroundTheory_AutomorphicForms_HermitianWitt
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_42.hex_bc.Def_GroundTheory_AutomorphicForms_HermitianDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix GroundTheory.LocalField
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {V V' : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → Fˣ) (x y : ι → E) :
    (diagForm (E := E) a).toSesq x y = ∑ i, conj F E (x i) * algebraMap F E (a i) * y i := by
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
  | (try unfold toSesq; try unfold conj; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
