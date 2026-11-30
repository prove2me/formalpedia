-- Prove2me | solution 1 for BookProof.HarmonicOscillator.harmonicOsc_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:03:38.588386+00:00
-- url     : https://prove2.me/submissions/7f21f6a7-b7c1-47bc-b5a5-7fe346bb1a11

-- Generated from ChapterHarmonicOscillatorEsa.lean — solution of BookProof.HarmonicOscillator.harmonicOsc_essentiallySelfAdjoint
import Mathlib
import Definitions.hex_a9.hex_d3.Def_ChapterHarmonicOscillatorEsa
import Theorems.hex_7f.hex_da.Thm_BookProof_HermiteStrichartzQG_hermiteCoreOp_essentiallySelfAdjoint
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.HarmonicOscillator




open MeasureTheory Polynomial BookProof.HermiteCore BookProof.HermiteStrichartzQG
open BookProof.FarisLavine

set_option maxHeartbeats 1000000 in
theorem solution :
    EssentiallySelfAdjointOn hermiteCore harmonicOscOp := hermiteCoreOp_essentiallySelfAdjoint harmonicSymbol
