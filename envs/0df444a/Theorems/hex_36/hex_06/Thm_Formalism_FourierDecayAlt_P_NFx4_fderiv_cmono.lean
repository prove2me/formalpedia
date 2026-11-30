-- Prove2me | Theorems.hex_36.hex_06.Thm_Formalism_FourierDecayAlt_P_NFx4_fderiv_cmono
-- name    : Formalism.FourierDecayAlt.P.NFx4.fderiv_cmono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:36:04.879328+00:00
-- url     : https://prove2.me/theorems/3606f414-d511-577b-b5c8-2b196fcbd4a2
-- title:
--   NFx4: fderiv cmono
-- statement:
--   The NFx4 construction uses the fderiv cmono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L242-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L242-L257

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono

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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}

theorem Formalism.FourierDecayAlt.P.NFx4.fderiv_cmono (ζ0 c : ℂ) (j l : ℕ) (w v : ℂ) :
    fderiv ℝ (fun x => c * mono ζ0 j l x) w v =
      (c * j * mono ζ0 (j - 1) l w) * v + (c * l * mono ζ0 j (l - 1) w) * star v := by sorry
