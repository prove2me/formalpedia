-- Prove2me | solution 1 for GlobalTheory.RepOver.el_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:56:16.334131+00:00
-- url     : https://prove2.me/submissions/0b378dfc-a9a8-4416-a45f-26bdfe16a209

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_21.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLargeStatement
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.RepOver
variable {S : Scheme.{0}} (F : (Over S)ᵒᵖ ⥤ Type 1)
namespace GlobalTheory.RepOver
theorem _root_.solution {V : Over S} {v v' : F.obj (op V)} (h : el F v = el F v') : v = v' :=
  eq_of_heq (Sigma.mk.inj h).2
end GlobalTheory.RepOver
