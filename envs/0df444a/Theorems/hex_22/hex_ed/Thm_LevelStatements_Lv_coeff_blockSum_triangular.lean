-- Prove2me | Theorems.hex_22.hex_ed.Thm_LevelStatements_Lv_coeff_blockSum_triangular
-- name    : LevelStatements.Lv.coeff_blockSum_triangular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:09:46.597923+00:00
-- url     : https://prove2.me/theorems/22ed8a13-f7dd-59f0-9d8c-e16e2c57cbe2
-- title:
--   Lv: coeff block Sum triangular
-- statement:
--   The Lv construction uses the coeff block Sum triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EqZeroOfBlockSumEqZero.lean#L124-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EqZeroOfBlockSumEqZero.lean#L124-L141

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries
variable {O : Type} [CommRing O]

theorem LevelStatements.Lv.coeff_blockSum_triangular {ι : PowerSeries O →ₐ[O] PowerSeries O} {m : ℕ} {w : PowerSeries O}
    (hX : ι X = w * X ^ m) (hm : 0 < m) (g : ℕ → O) (n : ℕ) :
    coeff n (powerSeriesBlockSum ι m (powerSeriesBlockSplit m g)) =
      coeff n (powerSeriesBlockSum ι m (powerSeriesBlockSplit m fun n' => if n' < n then g n' else 0)) +
        g n * constantCoeff w ^ (n / m) := by sorry
