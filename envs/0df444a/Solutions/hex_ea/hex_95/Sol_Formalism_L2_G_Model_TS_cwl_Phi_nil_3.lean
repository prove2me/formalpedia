-- Prove2me | solution 3 for Formalism.L2.G.Model.TS.cwl_Phi_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:39.912547+00:00
-- url     : https://prove2.me/submissions/71b8b4d4-9417-47a1-a2c9-aa765397dddb

import Definitions.hex_6c.hex_60.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FockPairingHighestWeight
import Definitions.hex_22.hex_00.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColSums
import Definitions.hex_fa.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_CwlApplyWordAppendSingle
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
variable {R : Type*} [CommRing R] {r n : ℕ}
theorem solution (G : MvPolynomial (Fin r × Fin n) (MvPolynomial (Fin r × Fin n) R)) :
    cwl_Phi [] G = G := by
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
  | (try unfold cwl_Phi; first | rfl | simp_all | ring | omega | grind | aesop)
