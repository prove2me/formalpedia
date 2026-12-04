-- Prove2me | Theorems.hex_1e.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_actA_fm_apply
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.actA_fm_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:11:17.233052+00:00
-- url     : https://prove2.me/theorems/1e828c38-fca5-5fea-8428-1889d18e5eae
-- title:
--   BStar: act A fm apply
-- statement:
--   The BStar construction uses the act A fm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L159-L166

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.actA_fm_apply {b : A P (DQ P)} {β : M.Ty P → M.Ty P → (DQ P).R}
    (hβ : ∀ π π', b π π' = (DQ P).fnP (β π π') (cjD P (β π π'))) (V : M.Ty P → SmQ P.r P.TT) (π : M.Ty P)
    (q : Qp P.r P.TT) : evQ P (actA P b V π) q = ∑ π', evD P q (β π π') * evQ P (V π') q := by sorry
