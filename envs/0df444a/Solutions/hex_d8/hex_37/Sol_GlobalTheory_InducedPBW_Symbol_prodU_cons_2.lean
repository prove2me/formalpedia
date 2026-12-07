-- Prove2me | solution 2 for GlobalTheory.InducedPBW.Symbol.prodU_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:12.565757+00:00
-- url     : https://prove2.me/submissions/5926f84e-1255-4996-9c1a-7578a6f6d34a

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_5d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdXEqMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Symbol
variable {p q : ℕ}
theorem solution (x : Mat p q) (l : List (Mat p q)) : prodU (x :: l) = ugι p q x * prodU l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
