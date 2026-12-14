-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.G7.continuous_blk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:01:31.217476+00:00
-- url     : https://prove2.me/submissions/b8fe9639-1d00-42fe-b25f-62756079ec72

import Mathlib
import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_fa.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionCriticalPoints
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G7
open Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P.G2
theorem solution {α : Type} [TopologicalSpace α] {n : ℕ} {A : α → Matrix (Fin n) (Fin n) ℂ}
    {b a : α → Fin n → ℂ} {e : α → ℂ} (hA : Continuous A) (hb : Continuous b) (ha : Continuous a)
    (he : Continuous e) : Continuous fun p => blk (A p) (b p) (a p) (e p) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold blk; first | fun_prop | continuity | measurability | simp_all | aesop)
