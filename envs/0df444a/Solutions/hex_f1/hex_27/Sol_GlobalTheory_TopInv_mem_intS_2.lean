-- Prove2me | solution 2 for GlobalTheory.TopInv.mem_intS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:53.376479+00:00
-- url     : https://prove2.me/submissions/29ba092d-7bd4-475e-bc67-d6d14ff9bd0b

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K]
theorem solution {P : HeightOneSpectrum (𝓞 E)} {a : E} : a ∈ intS P ↔ IntAt P a := by 
  exact Iff.rfl
