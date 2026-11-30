-- Prove2me | Theorems.hex_2f.hex_0f.Thm_WlocSk_NB_nset_upper
-- name    : WlocSk.NB.nset_upper
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:24:35.867132+00:00
-- url     : https://prove2.me/theorems/2f0f10cb-6dec-5763-8974-12fd1f7173ff
-- title:
--   NB: nset upper
-- statement:
--   The NB construction uses the nset upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DDMulApply.lean#L224-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DDMulApply.lean#L224-L251

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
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

theorem WlocSk.NB.nset_upper {g : Mx k r} (hg : g ∈ Nset k r) (i j : Fin (2 * r + k + 1))
    (h : ¬ wt k r j < wt k r i) : (g - 1) i j = 0 := by sorry
