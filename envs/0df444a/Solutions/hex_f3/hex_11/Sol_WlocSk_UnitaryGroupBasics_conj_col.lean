-- Prove2me | solution 1 for WlocSk.UnitaryGroupBasics.conj_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:21.511911+00:00
-- url     : https://prove2.me/submissions/4bf03c10-a8ed-4a5f-9b33-4adde40a1414

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_MulVecApplyOfRow
import Theorems.hex_86.hex_de.Thm_WlocSk_UnitaryGroupBasics_block_mul_col
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_cc.hex_41.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_block_mul_col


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
theorem _root_.solution {h h' g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hh : block k r h) (hh' : block k r h') (hinv : h * h' = 1) (hg : col k r g) :
    col k r (h * g * h') := by
  intro i j hj hi
  have term : ∀ q : Fin (2 * r + k + 1), (h * g) i q * h' q j = h i q * h' q j := by
    intro q
    by_cases h0 : h' q j = 0
    · rw [h0, mul_zero, mul_zero]
    · by_cases hjr : j.val < r
      · have hqj : q = j := by
          by_contra hne
          apply h0
          rw [hh'.1 q j (Or.inl hjr), if_neg hne]
        subst hqj
        rw [block_mul_col hh hg i q hj hi]
      · have hqW : r ≤ q.val ∧ q.val ≤ r + k := by
          by_contra hc
          apply h0
          have hne : q ≠ j := by
            intro e
            subst e
            omega
          rw [hh'.2 q j (by omega), if_neg hne]
        rw [block_mul_col hh hg i q hqW.2 (by omega)]
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun q _ => term q), ← Matrix.mul_apply, hinv,
    Matrix.one_apply]
end WlocSk.UnitaryGroupBasics
