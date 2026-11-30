-- Prove2me | Theorems.hex_26.hex_54.Thm_Formalism_MainNotions_BridgeLemma_size_product_bound
-- name    : Formalism.MainNotions.BridgeLemma.size_product_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:00:42.290978+00:00
-- url     : https://prove2.me/theorems/26543e20-6f02-57cf-a0f5-375b800444c9
-- title:
--   Bridge Lemma: size product bound
-- statement:
--   The Bridge Lemma construction uses the size product bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L381-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L381-L471

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped ENNReal
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.BridgeLemma.size_product_bound (D : D7) (large₂ : SizeData₂ D) {K Cb secondBesselConstant Cn CM e θ gain Q : ℝ}
    (hK : 0 ≤ K) (hCB2 : 1 ≤ secondBesselConstant) (hCn : 0 ≤ Cn) (hCM : 0 ≤ CM) (he0 : 0 ≤ e) (he : e ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ large₂.sc.b ^ (Cn * (D.R.m : ℝ) ^ 2)) (hgain : 0 ≤ gain) (hQ : 0 ≤ Q) :
    gain * large₂.sc.b ^ (K * (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ)) * Real.exp (Cb * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) *
        secondBesselConstant ^ (D.R.f * (D.R.rS + 1)) *
        (θ ^ (2 * D.R.f) * large₂.sc.b ^ (CM * (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ)) * ((1 + e) * Q)) ≤
      gain * Real.exp ((K + Cb + Real.log secondBesselConstant + 2 * Cn + CM + 1) * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) * Q := by sorry
