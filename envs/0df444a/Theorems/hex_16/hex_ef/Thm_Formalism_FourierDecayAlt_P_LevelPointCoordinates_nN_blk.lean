-- Prove2me | Theorems.hex_16.hex_ef.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_nN_blk
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.nN_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:37:47.769498+00:00
-- url     : https://prove2.me/theorems/16ef70bb-cd85-5b23-a7e8-7575d2efb8f0
-- title:
--   Level Point Coordinates: n N blk
-- statement:
--   The Level Point Coordinates construction uses the n N blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L156-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L156-L173

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.nN_blk (hj : j + 1 ≤ r) (a : Fin j → ℂ) :
    nN k r j hj a = D.castM (by omega : j + 1 + (r - (j + 1)) = r)
      (U.blk3 (-∑ b : Fin j, conj (a b) • Matrix.single b.castSucc (Fin.last j) 1) 0 0 0 0 0 0 0
        (∑ b : Fin j, a b • Matrix.single (Fin.last j).rev b.castSucc.rev 1)) := by sorry
