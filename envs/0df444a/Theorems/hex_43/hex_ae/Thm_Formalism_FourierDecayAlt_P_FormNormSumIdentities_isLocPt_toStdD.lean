-- Prove2me | Theorems.hex_43.hex_ae.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_isLocPt_toStdD
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.isLocPt_toStdD
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:07:43.013322+00:00
-- url     : https://prove2.me/theorems/43aeeab9-8d4c-5ec2-a070-0a9c399deed1
-- title:
--   Form Norm Sum Identities: is Loc Pt to Std D
-- statement:
--   The Form Norm Sum Identities construction uses the is Loc Pt to Std D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L45-L48

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.isLocPt_toStdD (r : ℕ) {g : ℝ} (hg : 0 < g) (b : ℕ) (P : C.LPt) (i : ℕ) :
    D.IsLocPt (D.toStd r g b P) i ↔ D.IsLocPt P i := by sorry
