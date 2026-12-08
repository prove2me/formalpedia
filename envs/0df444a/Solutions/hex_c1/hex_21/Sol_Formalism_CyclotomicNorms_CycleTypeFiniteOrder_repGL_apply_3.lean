-- Prove2me | solution 3 for Formalism.CyclotomicNorms.CycleTypeFiniteOrder.repGL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:45.3322+00:00
-- url     : https://prove2.me/submissions/3fc6094b-c781-4993-b47f-e98a1082c2b3

import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_91.hex_d3.Def_Formalism_GaloisIrreducibility_NoSolvableTransitive
import Definitions.hex_04.hex_f2.Def_Lemmata_GeneralBFactSecondBis_Imports
import Definitions.hex_9f.hex_9a.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_IrreducibilityOfRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open Formalism Formalism.CyclotomicNorms Formalism.CyclotomicNorms.CycleTypeFiniteOrder
variable {K : Type*} [Field K] {N : ℕ}
theorem solution (A : GL (Fin N) K) (x : Fin N → K) :
    repGL A x = Matrix.mulVec (A : Matrix (Fin N) (Fin N) K) x := by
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
