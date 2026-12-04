-- Prove2me | Theorems.hex_24.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_EigenvectorOrthogonality_frame_move
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.EigenvectorOrthogonality.frame_move
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:33:53.130482+00:00
-- url     : https://prove2.me/theorems/24483c4a-d4d5-589e-8b97-b3c4d3145349
-- title:
--   Eigenvector Orthogonality: frame move
-- statement:
--   The Eigenvector Orthogonality construction uses the frame move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoEigOrth.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoEigOrth.lean#L21-L36

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_c3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoEigOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.EigenvectorOrthogonality
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.EigenvectorOrthogonality.frame_move {z e : Fin (2 * r + k + 1) → ℂ} {h : Mx k r} (hh : h ∈ UWset k r z) (he : h *ᵥ e = e) {m : ℕ}
    {F : Fin m → Fin (2 * r + k + 1) → ℂ} (hF : IsFrameOf k r [z, e] F) :
    IsFrameOf k r [z, e] (fun p => h *ᵥ F p) := by sorry
