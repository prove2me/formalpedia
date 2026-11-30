-- Prove2me | solution 1 for WlocSk.UnitaryGroupBasics.psiGen_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:20:09.707451+00:00
-- url     : https://prove2.me/submissions/d2cd140c-f9d4-460d-87be-c09d479ec262

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_MulVecApplyOfRow
import Theorems.hex_e5.hex_ec.Thm_WlocSk_UnitaryGroupBasics_uw_block
import Theorems.hex_25.hex_90.Thm_WlocSk_UnitaryGroupBasics_uw_inv
import Theorems.hex_e0.hex_54.Thm_WlocSk_UnitaryGroupBasics_ellA_conj
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv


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
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ)
    {h m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hh : h ∈ UWset k r z) : psiGen k r z c (h⁻¹ * m * h) = psiGen k r z c m := by
  have hinv := uw_inv hh
  unfold psiGen
  congr 4
  apply Finset.sum_congr rfl
  intro a _
  rw [ellA_conj z (uw_block hinv) (uw_block hh) hh.2.2 a]
end WlocSk.UnitaryGroupBasics
