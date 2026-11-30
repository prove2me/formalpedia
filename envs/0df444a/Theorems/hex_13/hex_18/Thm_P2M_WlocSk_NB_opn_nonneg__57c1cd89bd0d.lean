-- Prove2me | Theorems.hex_13.hex_18.Thm_P2M_WlocSk_NB_opn_nonneg__57c1cd89bd0d
-- name    : P2M_WlocSk_NB_opn_nonneg__57c1cd89bd0d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:19.601065+00:00
-- url     : https://prove2.me/theorems/13186e0c-6de5-5595-9946-1ee3f9bfe59e
-- title:
--   P2 M Wloc Sk NB opn nonneg  57c1cd89bd0d: P2 M Wloc Sk NB opn nonneg  57c1cd89bd0d
-- statement:
--   The P2 M Wloc Sk NB opn nonneg  57c1cd89bd0d construction uses the P2 M Wloc Sk NB opn nonneg  57c1cd89bd0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartNormBound.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartNormBound.lean#L11-L12

import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Definitions.hex_7f.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}

theorem P2M_WlocSk_NB_opn_nonneg__57c1cd89bd0d {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ Formalism.L2.SG.WuDecay.opn M := by sorry

alias «WlocSk».«NB».«opn_nonneg'» := P2M_WlocSk_NB_opn_nonneg__57c1cd89bd0d
