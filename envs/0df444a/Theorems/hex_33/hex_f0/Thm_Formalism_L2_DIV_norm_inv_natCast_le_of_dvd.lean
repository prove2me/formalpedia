-- Prove2me | Theorems.hex_33.hex_f0.Thm_Formalism_L2_DIV_norm_inv_natCast_le_of_dvd
-- name    : Formalism.L2.DIV.norm_inv_natCast_le_of_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:45.001982+00:00
-- url     : https://prove2.me/theorems/33f0d456-13f4-547a-99ca-373403e07c9d
-- title:
--   DIV: norm inv nat Cast le of dvd
-- statement:
--   The DIV construction uses the norm inv nat Cast le of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormInvNatCastLeOfDvd.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormInvNatCastLeOfDvd.lean#L38-L46

import Definitions.hex_c0.hex_be.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_Statement
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds

theorem Formalism.L2.DIV.norm_inv_natCast_le_of_dvd (l : ℕ) [hl : Fact l.Prime] {c D : ℕ} (hD : D ≠ 0) (hc : c ∣ D) :
    ‖((c : ℕ) : ℂ_[l])⁻¹‖ ≤ ‖(l : ℂ_[l])‖ ^ (-(padicValNat l D : ℝ)) := by sorry
