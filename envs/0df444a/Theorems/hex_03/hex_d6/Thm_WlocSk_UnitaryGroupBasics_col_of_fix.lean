-- Prove2me | Theorems.hex_03.hex_d6.Thm_WlocSk_UnitaryGroupBasics_col_of_fix
-- name    : WlocSk.UnitaryGroupBasics.col_of_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:21:52.329321+00:00
-- url     : https://prove2.me/theorems/03d6c58a-1a5d-57dc-b312-916daa4b76c8
-- title:
--   Unitary Group Basics: col of fix
-- statement:
--   The Unitary Group Basics construction uses the col of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/MulVecApplyOfRow.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/MulVecApplyOfRow.lean#L11-L16

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_MulVecApplyOfRow
import Theorems.hex_e3.hex_bc.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_col_of_fix
import Theorems.hex_da.hex_86.Thm_Formalism_MainNotions_S_Pv_Frames_col_of_fix
import Theorems.hex_6f.hex_84.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_col_of_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
noncomputable section
open WlocSk WlocSk.UnitaryGroupBasics
variable {k r : ℕ}

theorem WlocSk.UnitaryGroupBasics.col_of_fix {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    {c : Fin (2 * r + k + 1)} (hc : h *ᵥ bvec c = bvec c) (p : Fin (2 * r + k + 1)) :
    h p c = if p = c then 1 else 0 := by sorry
