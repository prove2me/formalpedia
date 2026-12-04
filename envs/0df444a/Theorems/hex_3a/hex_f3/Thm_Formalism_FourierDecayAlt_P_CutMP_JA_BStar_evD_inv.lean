-- Prove2me | Theorems.hex_3a.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_inv
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.evD_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:03:28.760692+00:00
-- url     : https://prove2.me/theorems/3af35cb7-91d9-5108-9b31-c246ee9e207e
-- title:
--   BStar: ev D inv
-- statement:
--   The BStar construction uses the ev D inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L248-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L248-L250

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.evD_inv (hTT : 0 ≤ P.TT) (v : M.Var P.r) (q : Qp P.r P.TT) :
    evD P q ((DQ P).inv ((DQ P).x v)) = (coordE v q.1)⁻¹ := by sorry
