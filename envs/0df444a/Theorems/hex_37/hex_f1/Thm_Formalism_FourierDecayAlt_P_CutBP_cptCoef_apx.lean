-- Prove2me | Theorems.hex_37.hex_f1.Thm_Formalism_FourierDecayAlt_P_CutBP_cptCoef_apx
-- name    : Formalism.FourierDecayAlt.P.CutBP.cptCoef_apx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:59:56.718385+00:00
-- url     : https://prove2.me/theorems/37f1a97e-9d21-52e2-a013-9b2d44b107a4
-- title:
--   Cut BP: cpt Coef apx
-- statement:
--   The Cut BP construction uses the cpt Coef apx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutDec.lean#L19-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutDec.lean#L19-L85

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.cptCoef_apx {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
    {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} {χ : ℝ → ℝ} (hχ : C6.IsCut0 χ) (hF : B.CkOn ⊤ (B.GV P.k P.r) F) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) : KB.CptCoef Bs (apx (D.cutF Bs χ F ε) n) := by sorry
