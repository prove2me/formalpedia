-- Prove2me | Theorems.hex_3e.hex_b9.Thm_PI_UnitaryDimensionFormula_adAd_val_g
-- name    : PI.UnitaryDimensionFormula.adAd_val_g
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:46:35.039663+00:00
-- url     : https://prove2.me/theorems/3eb9640b-8a59-56b1-abfe-1d22d1666160
-- title:
--   Unitary Dimension Formula: ad Ad val g
-- statement:
--   The Unitary Dimension Formula construction uses the ad Ad val g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDAdP.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDAdP.lean#L18-L24

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_d4.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDAdP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField IsDedekindDomain
open PI PI.UnitaryDimensionFormula
variable {F : Type} [Field F] [NumberField F]

theorem PI.UnitaryDimensionFormula.adAd_val_g (g : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (g : v.adicCompletion F) = v.intValuation (g : 𝓞 F) := by sorry
