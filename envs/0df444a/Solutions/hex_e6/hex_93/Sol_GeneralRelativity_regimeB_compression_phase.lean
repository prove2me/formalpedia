-- Prove2me | solution 1 for GeneralRelativity.regimeB_compression_phase
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-11T23:01:09.993016+00:00
-- url     : https://prove2.me/submissions/7b885daa-f299-4e4b-a3a0-182128bca141

import Mathlib
import Definitions.hex_01.hex_05.Def_GeometricThermodynamicsRegimeB

open GeneralRelativity in
theorem _root_.solution (t : Real) :
    isCompressionPhase t 0 0 0 0 <-> t >= 0 := by
  unfold isCompressionPhase
  simp
