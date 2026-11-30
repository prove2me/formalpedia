-- Prove2me | Theorems.hex_0e.hex_6f.Thm_Formalism_MainNotions_DIV_size_tail_bounds_of
-- name    : Formalism.MainNotions.DIV.size_tail_bounds_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:13:00.776368+00:00
-- url     : https://prove2.me/theorems/0e6fcd93-bfae-51fb-b383-f63612f268bc
-- title:
--   DIV: size tail bounds of
-- statement:
--   The DIV construction uses the size tail bounds of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L775-L805
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/LogDiscriminantLeSquareSizeFamily.lean#L775-L805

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

theorem Formalism.MainNotions.DIV.size_tail_bounds_of (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hS : Formalism.MainNotions.SizesAt L) (Cn Cq : ℝ)
    (hCn : P.CYL + 1 ≤ Cn) (hCq : Cq ≤ 2 * L.Ct + 5) :
    |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps ∧
    L.sc.x ^ Cq < (D.host.q : ℝ) ∧ L.sc.x ^ Cq < (D.host.d : ℝ) ∧
    Real.log D.host.q ≤ L.sc.x ^ (L.sc.eps / 4) ∧ Real.log D.host.d ≤ L.sc.x ^ (L.sc.eps / 4) ∧
    (∀ i, D.host.g i % LevelStarExponents.condE D = 1 ∧ ((D.R.k : ℝ) * L.sc.b) ^ 8 ≤ (D.host.g i : ℝ) ∧
      Real.log (D.host.g i) ≤ Cn * L.sc.L) := by sorry
