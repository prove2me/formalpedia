-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.Dp_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:39:33.71404+00:00
-- url     : https://prove2.me/submissions/6fa49a1e-fabe-4ac0-b07a-7aec52fd76ac

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ) :
    ∀ g ∈ Dp k r z z', zetaL k r z z' (Fin.last r) g ∈ {w : ℂ | Tz k r z * Tz k r z' < Complex.normSq w} := by
  intro g hg
  have h : 0 < GGl k r z z' g := hg
  unfold GGl at h
  show Tz k r z * Tz k r z' < Complex.normSq (zetaL k r z z' (Fin.last r) g)
  linarith
end Formalism.FourierDecayAlt.P.NFx4
