-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.betaZ_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:39.801482+00:00
-- url     : https://prove2.me/submissions/c32d95fd-11bb-4344-bca1-b24ef86055e1

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section
theorem solution (κ : ℝ) : betaZ κ 1 = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold betaZ; first | rfl | simp_all | ring | omega | grind | aesop)
