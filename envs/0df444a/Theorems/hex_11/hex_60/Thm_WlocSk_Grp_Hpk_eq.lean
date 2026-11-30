-- Prove2me | Theorems.hex_11.hex_60.Thm_WlocSk_Grp_Hpk_eq
-- name    : WlocSk.Grp.Hpk_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:22:17.791034+00:00
-- url     : https://prove2.me/theorems/1160de29-8b88-5bc0-914d-b8d963a89e53
-- title:
--   Grp: Hpk eq
-- statement:
--   The Grp construction uses the Hpk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/Unfold.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/Unfold.lean#L34-L43

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_6c.hex_ba.Thm_Formalism_FourierDecayAlt_P_B2x3_Hpk_eq
import Theorems.hex_8e.hex_2e.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
open WlocSk.Grp

theorem WlocSk.Grp.Hpk_eq (k r : ℕ) (i j : Fin (2 * r + k + 1)) :
    Formalism.QuantumDeterminants.Hpk k r i j = if j = sig k r i then sgn k r i else 0 := by sorry
