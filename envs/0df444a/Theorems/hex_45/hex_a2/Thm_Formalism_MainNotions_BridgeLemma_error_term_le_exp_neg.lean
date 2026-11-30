-- Prove2me | Theorems.hex_45.hex_a2.Thm_Formalism_MainNotions_BridgeLemma_error_term_le_exp_neg
-- name    : Formalism.MainNotions.BridgeLemma.error_term_le_exp_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:54:36.538769+00:00
-- url     : https://prove2.me/theorems/45a297b8-f08b-51b9-be18-3bd194857772
-- title:
--   Bridge Lemma: error term le exp neg
-- statement:
--   The Bridge Lemma construction uses the error term le exp neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L635-L663
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L635-L663

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.BridgeLemma.error_term_le_exp_neg (k f L r Ce b : ℝ) (hb : b = Real.exp L) (hCe : 0 ≤ Ce) (hCb : 8 * Ce ≤ b) (hkL : 512 * L ≤ k)
    (hfk : f ≤ k) (hf : 2 ≤ f) (hL : 1 < L) (e2 : (2 : ℝ) ^ (-(k - 2 * r - 5)) ≤ Real.exp (-(k / 2))) :
    Ce * (f * (2 : ℝ) ^ (2 - (k - 2 * r - 3))) ≤ Real.exp (-(7 * L)) := by sorry
