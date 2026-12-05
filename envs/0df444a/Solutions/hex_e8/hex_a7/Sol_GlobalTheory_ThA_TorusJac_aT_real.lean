-- Prove2me | solution 1 for GlobalTheory.ThA.TorusJac.aT_real
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:09:00.269688+00:00
-- url     : https://prove2.me/submissions/37fc92e0-fe1e-496e-ad55-9ea20e975422

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem solution (t : ℝ) : aT k r (t : ℂ) = B.aDil k r t := by
  unfold aT B.aDil
  congr 1
  funext i
  split_ifs <;> simp
