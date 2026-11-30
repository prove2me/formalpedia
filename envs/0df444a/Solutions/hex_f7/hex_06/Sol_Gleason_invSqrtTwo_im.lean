-- Prove2me | solution 1 for Gleason.invSqrtTwo_im
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:47:34.594973+00:00
-- url     : https://prove2.me/submissions/c07ee592-bab6-4299-963a-2cae40eb2ec3

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution : invSqrtTwo.im = 0 := rfl
end Gleason
