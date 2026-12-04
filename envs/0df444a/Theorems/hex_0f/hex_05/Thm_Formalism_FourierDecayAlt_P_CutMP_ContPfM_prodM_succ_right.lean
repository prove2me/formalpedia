-- Prove2me | Theorems.hex_0f.hex_05.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPfM_prodM_succ_right
-- name    : Formalism.FourierDecayAlt.P.CutMP.ContPfM.prodM_succ_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:21:59.700672+00:00
-- url     : https://prove2.me/theorems/0f0594f1-4235-5efd-a355-8b6f68d0c03a
-- title:
--   Cont Pf M: prod M succ right
-- statement:
--   The Cont Pf M construction uses the prod M succ right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMContPf.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMContPf.lean#L40-L43

import Definitions.hex_02.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMCont
import Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
import Definitions.hex_10.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMContPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.ContPfM
variable {R : Type*} [Ring R] (a c d : ℕ → R)
variable {a c d}

theorem Formalism.FourierDecayAlt.P.CutMP.ContPfM.prodM_succ_right (lo n : ℕ) : prodM a c d lo (n + 1) = prodM a c d lo n * Mi a c d (lo + n) := by sorry
