-- Prove2me | Theorems.hex_41.hex_4c.Thm_Formalism_MainNotions_DIV_SizeL3bodyF_of
-- name    : Formalism.MainNotions.DIV.SizeL3bodyF_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:50:42.79913+00:00
-- url     : https://prove2.me/theorems/414c2781-16f0-5904-880f-ae868c19dc02
-- title:
--   DIV: Size L3body F of
-- statement:
--   The DIV construction uses the Size L3body F of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L756-L771
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L756-L771

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.DIV.SizeL3bodyF_of (Cn CP AP Cq C6 : ℝ) (hCn : 0 ≤ Cn) (hSet : placeRankTwoOne.SlopeSettingFamily Fm Cn CP AP Cq)
    (hTu : Formalism.MainNotions.TuSize Fm) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ _ : Fm.x1 < x, ∀ i : Fm.Ix x,
      ∀ j ∈ SizeData₂.lifts (Fm.D x i),
        (∑ τ : (Fm.D x i).what₂.Tau, DV.wSz (Fm.D x i) j τ *
            (2 * placeRankTwoOne.qS (Fm.D x i) j * (2 * Real.log (placeRankTwoOne.rdK (Fm.D x i)) - Real.log (Fm.D x i).host.rdE))) +
          2 * C6 * placeRankTwoOne.LL0 (Fm.D x i) (Fm.L x i) * placeRankTwoOne.normU (Fm.D x i) j (placeRankTwoOne.wI (Fm.D x i) j) +
            2 * (Fm.L x i).sc.b ≤
          (6 + 8 * max C6 0 * (7 + Cn)) * (Fm.L x i).B0 * Real.log (Real.log (Fm.L x i).sc.x) := by sorry
