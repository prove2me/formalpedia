-- Prove2me | solution 1 for WlocSk.UnitaryGroupBasics.uw_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:51:32.609853+00:00
-- url     : https://prove2.me/submissions/cd71d858-63a9-4fad-96dc-04bbbcefd196

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_MulVecApplyOfRow
import Theorems.hex_3e.hex_75.Thm_WlocSk_UnitaryGroupBasics_row_of_fixed_col
import Theorems.hex_f0.hex_e8.Thm_WlocSk_UnitaryGroupBasics_uw_fixed_col
import Theorems.hex_30.hex_c0.Thm_WlocSk_UnitaryGroupBasics_tau_out
import Theorems.hex_49.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_row_of_fixed_col
import Theorems.hex_a5.hex_70.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_out
import Theorems.hex_d7.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_tau
import Theorems.hex_ec.hex_36.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_fixed_col
import Theorems.hex_96.hex_54.Thm_WlocSk_UnitaryGroupBasics_tau_tau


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
namespace WlocSk.UnitaryGroupBasics
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ}
    {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hh : h ∈ UWset k r z) :
    block k r h := by
  refine ⟨fun i j hj => uw_fixed_col hh j hj i, fun i j hi => ?_⟩
  have := row_of_fixed_col hh.1 (tau k r i) (uw_fixed_col hh _ (tau_out i hi)) j
  rw [tau_tau] at this
  exact this
end WlocSk.UnitaryGroupBasics
