-- Prove2me | solution 3 for GlobalTheory.ShellU.mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:48.50373+00:00
-- url     : https://prove2.me/submissions/f06766ad-a366-4720-8627-5f4e75a281b9

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_2b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylCellUnitaryGroupLongSimpleReflectionIff
import Definitions.hex_2b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylCellStabilizerMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.ShellU
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution {j : ℤ} {b : L} : b ∈ ball L j ↔ Valued.v b ≤ WithZero.exp j := by 
  exact Iff.rfl
