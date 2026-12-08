-- Prove2me | solution 3 for Formalism.L2.G.Model.sw_rowGen_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:42:43.347768+00:00
-- url     : https://prove2.me/submissions/591665f1-e8d2-42d4-b726-be3704e45a1a

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_67.hex_1a.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowdivLemmas
import Definitions.hex_dd.hex_a4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowDivZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.GradedWeylDivisibility
variable (R : Type) [CommRing R] {r n : ℕ}
theorem solution (a b : Fin r) (c : R) :
    rowGen R a b (C c : MvPolynomial (Fin r × Fin n) R) = Polynomial.C (C c) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold MvPolynomial; try unfold Polynomial.C; first | rfl | omega | ring | norm_num | simp_all | grind)
