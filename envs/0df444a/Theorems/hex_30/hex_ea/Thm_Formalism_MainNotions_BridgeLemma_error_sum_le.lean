-- Prove2me | Theorems.hex_30.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_error_sum_le
-- name    : Formalism.MainNotions.BridgeLemma.error_sum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:54:34.543918+00:00
-- url     : https://prove2.me/theorems/30eac8e1-af7a-5721-8502-803d4c553612
-- title:
--   Bridge Lemma: error sum le
-- statement:
--   The Bridge Lemma construction uses the error sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PrimeIdealNormRpowSumLe.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PrimeIdealNormRpowSumLe.lean#L99-L105

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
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
open NumberField IsDedekindDomain Ideal

theorem Formalism.MainNotions.BridgeLemma.error_sum_le (D : Formalism.BasicNotions.D7) (Ce : ℝ) (hCe : 0 ≤ Ce) (hk : (2 : ℝ) ≤ (D.R.k : ℝ) - 2 * D.R.rS - 3) :
    Formalism.MainNotions.S.eSum D Ce ≤ Ce * ((D.R.f : ℝ) * 2 ^ (2 - ((D.R.k : ℝ) - 2 * D.R.rS - 3))) := by sorry
