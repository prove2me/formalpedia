-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.smulR_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T19:11:03.797517+00:00
-- url     : https://prove2.me/submissions/12669d96-155e-4c7d-bc38-7f9aff5f830b

import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 400000 in
theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (c : X →L[ℝ] ℂ) (e : E) (v : X) : smulR c e v = c v • e := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [smulR]; done)
  | (simp [smulR] <;> ring)
  | (unfold smulR <;> simp)
  | (simp only [smulR] <;> rfl)
