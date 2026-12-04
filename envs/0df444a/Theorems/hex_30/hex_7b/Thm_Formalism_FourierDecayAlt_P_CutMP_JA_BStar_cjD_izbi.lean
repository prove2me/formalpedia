-- Prove2me | Theorems.hex_30.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_izbi
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.cjD_izbi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:11:17.947023+00:00
-- url     : https://prove2.me/theorems/307bdaf6-c2a9-530f-b03b-96a31120c789
-- title:
--   BStar: cj D izbi
-- statement:
--   The BStar construction uses the cj D izbi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L338-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L338-L339

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
variable {P}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.cjD_izbi (hTT : 0 ≤ P.TT) : cjD P ((DQ P).inv ((DQ P).x M.vzb)) = (DQ P).inv ((DQ P).x M.vz) := by sorry
