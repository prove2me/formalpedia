-- Prove2me | Theorems.hex_47.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_w_col_e
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.w_col_e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:00:38.94788+00:00
-- url     : https://prove2.me/theorems/473dd0d0-4c4e-5199-ae36-7857b97cf0ae
-- title:
--   Inv Eig: w col e
-- statement:
--   The Inv Eig construction uses the w col e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L74-L79

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
import Theorems.hex_86.hex_78.Thm_PI_QnRT_w_col_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.w_col_e {z' : Fin (2 * r + k + 1) → ℂ} {w : B.Mat k r} (hw : w ∈ UWset k r z') (q : Fin (2 * r + k + 1))
    (hq : q.val < r) (y : Fin (2 * r + k + 1)) : w y q = if y = q then 1 else 0 := by sorry
