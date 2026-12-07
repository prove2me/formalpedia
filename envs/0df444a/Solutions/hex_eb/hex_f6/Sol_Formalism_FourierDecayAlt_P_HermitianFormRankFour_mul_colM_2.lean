-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.HermitianFormRankFour.mul_colM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:28.082616+00:00
-- url     : https://prove2.me/submissions/ced571d0-e7f4-4c6b-98fa-7a16ff9fe17d

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_6e.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
open Formalism.FourierDecayAlt.P.HermitianFormRankFour
variable {N K J : Type} [Fintype N] [Fintype K] [Fintype J] [DecidableEq N] [DecidableEq K] [DecidableEq J]
variable {V : Matrix N K ℂ} {C : Matrix N J ℂ} {Vd : Matrix K N ℂ} {Cd : Matrix J N ℂ}
theorem solution (h : Matrix N N ℂ) (U : J → N → ℂ) : h * colM U = colM fun j => h *ᵥ U j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
