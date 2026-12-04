-- Prove2me | Theorems.hex_00.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_sq_unit_normalization
-- name    : Formalism.FourierDecayAlt.P.CutBP.norm_sq_unit_normalization
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:06:15.629272+00:00
-- url     : https://prove2.me/theorems/00d1e467-f736-588b-bd96-3af76a139a22
-- title:
--   Cut BP: norm sq unit normalization
-- statement:
--   The Cut BP construction uses the norm sq unit normalization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L131-L139

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.norm_sq_unit_normalization (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (h0 : 0 < TBB.jN2 p F)
    (ht : TBB.jN2 p F < ⊤) : TBB.jN2 p (unitF p F) = 1 := by sorry
