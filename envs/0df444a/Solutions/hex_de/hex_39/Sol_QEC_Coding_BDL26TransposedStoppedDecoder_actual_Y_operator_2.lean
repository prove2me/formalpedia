-- Prove2me | solution 2 for QEC.Coding.BDL26TransposedStoppedDecoder.actual_Y_operator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:43:43.827046+00:00
-- url     : https://prove2.me/submissions/c6e4e315-aa70-4381-9212-c3e808e31b17

import Definitions.hex_f9.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder_Base
import Definitions.hex_d7.hex_66.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_History
import Definitions.hex_28.hex_2f.Def_QEC_Coding_CSS_DaviesLocality
import Definitions.hex_81.hex_c3.Def_QEC_Coding_CSS_Distance
import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TransposedStoppedDecoder
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RZMap1CoordinateBridge MultiscaleDecoder
open PauliSymplectic BDL26CSSHamiltonian
open scoped Classical BigOperators
theorem solution (S : OddScale) (n : Nat) (q : Physical S (n + 2)) :
    CSSDaviesLocality.coupling q .y = Complex.I •
      (Semantics.Qubit.localX q * Semantics.Qubit.localZ q) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
