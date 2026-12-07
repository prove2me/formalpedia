-- Prove2me | solution 2 for Formalism.REAL.ew_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:24.404487+00:00
-- url     : https://prove2.me/submissions/aca3bbd0-9563-47e0-badd-d0ed455ead16

import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b5.hex_34.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_NoncompactGeneratorRaisesPfil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Finset
noncomputable section
open Formalism Formalism.REAL
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (ε : Fin n → Bool)
    (E : Fin n → Fin n → Module.End ℂ V) (u : V)
theorem solution (p : Fin n × Fin n) (w : List (Fin n × Fin n)) (y : V) :
    ew E (p :: w) y = E p.1 p.2 (ew E w y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
