-- Prove2me | solution 2 for QEC.Coding.BitTuring.UnaryArithmetic.FactorTest.halt_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:56.419481+00:00
-- url     : https://prove2.me/submissions/20794c9a-4e87-4ec3-af1a-9b78fd537544

import Definitions.hex_8b.hex_4f.Def_QEC_Coding_BitTuring_UnaryComparison
import Definitions.hex_85.hex_5d.Def_QEC_Coding_BitTuring_UnaryFactorTest
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.FactorTest
open Turing StateTransition
theorem solution (d : List Bool) : machine.halt d = finalHalt d := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
