-- Prove2me | solution 1 for FirstPassageLinearTransport.stageLength_isFirstPassage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:27:27.57581+00:00
-- url     : https://prove2.me/submissions/67915c74-8232-44ed-8bff-359851195b79

import Definitions.hex_f9.hex_30.Def_FirstPassageLinearTransport_BarrierDensity
import Definitions.hex_24.hex_fc.Def_FirstPassageLinearTransport_Transport
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
import Theorems.hex_19.hex_45.Thm_FirstPassageLinearTransport_boundedFirstPassage_isFirstPassage
import Theorems.hex_7f.hex_a1.Thm_FirstPassageLinearTransport_bounded_passage_exists
import Theorems.hex_d0.hex_97.Thm_FirstPassageLinearTransport_stageLength_eq_bounded

set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGood eta) :
    IsFirstPassage (targetScale r M) n (stageLength p n) := by
  rw [stageLength_eq_bounded p hM hnShell]
  exact boundedFirstPassage_isFirstPassage
    (bounded_passage_exists p hM hnShell hnGood)
end FirstPassageLinearTransport
