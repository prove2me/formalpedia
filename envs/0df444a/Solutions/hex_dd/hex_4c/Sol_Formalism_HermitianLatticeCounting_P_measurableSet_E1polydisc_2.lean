-- Prove2me | solution 2 for Formalism.HermitianLatticeCounting.P.measurableSet_E1polydisc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:28:42.355411+00:00
-- url     : https://prove2.me/submissions/7413958f-8fe4-4540-9b8e-761a481a3e08

import Mathlib
import Definitions.hex_74.hex_e8.Def_Formalism_FlagUnipotentLattices_UnipotentStabiliserCharacterisation
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open Finset Real MeasureTheory Formalism.HermitianLatticeCounting.ExpansionTerms
theorem solution {ι : Type} [Fintype ι] (ro : ℝ) (D : ι → ℂ) : MeasurableSet (CenteredPolydisc ro D) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold CenteredPolydisc; first | fun_prop | continuity | measurability | simp_all | aesop)
