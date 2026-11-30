-- Prove2me | Theorems.hex_42.hex_cd.Thm_Formalism_MainNotions_BridgeLemV_classNumber_le
-- name    : Formalism.MainNotions.BridgeLemV.classNumber_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:15.100902+00:00
-- url     : https://prove2.me/theorems/42cdc16d-836c-5dac-a60e-8faddeb5989d
-- title:
--   Bridge Lem V: class Number le
-- statement:
--   The Bridge Lem V construction uses the class Number le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemV.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemV.lean#L41-L48

import Definitions.hex_fc.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVN
import Definitions.hex_8e.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVL
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_27.hex_55.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CovolumeIntegerLatticeEq
import Definitions.hex_c9.hex_07.Def_Formalism_FlagUnipotentLattices_ArithmeticIdentityEntries
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemV
open NumberField Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.MainNotions.BridgeLemV.classNumber_le (hK : IsCMUnram K) :
    (classNumber K : ℝ) ≤ (2 * vInv K) ^ fDeg K * (1 + (fDeg K : ℝ) * Real.log (2 * vInv K)) ^ (2 * fDeg K) := by sorry
