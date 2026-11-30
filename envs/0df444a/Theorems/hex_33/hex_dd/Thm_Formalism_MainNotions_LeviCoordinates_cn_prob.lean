-- Prove2me | Theorems.hex_33.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_cn_prob
-- name    : Formalism.MainNotions.LeviCoordinates.cn_prob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:21:56.096869+00:00
-- url     : https://prove2.me/theorems/33dd5906-6355-5e04-b54d-7faab8f6fe39
-- title:
--   Levi Coordinates: cn prob
-- statement:
--   The Levi Coordinates construction uses the cn prob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnTwoPowMul.lean#L27-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnTwoPowMul.lean#L27-L66

import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Definitions.hex_f0.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndRefine
import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_prob : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ Cv Cres : ℝ, 1 ≤ Cv → ∃ n₁ : ℕ, ∀ (X : CData) (S : CSize X) (n₀ : ℕ) (A C₁ : ℝ),
    n₁ ≤ X.I.n → X.HypB n₀ A → cn_tauS X C₁ ≤ 1 / 2 → X.FinVol → S.Strata → S.Density → S.KappaVol Cv →
    cn_ResBound X Cres → X.ProbMod c₂ (S.Mod C₁) := by sorry
