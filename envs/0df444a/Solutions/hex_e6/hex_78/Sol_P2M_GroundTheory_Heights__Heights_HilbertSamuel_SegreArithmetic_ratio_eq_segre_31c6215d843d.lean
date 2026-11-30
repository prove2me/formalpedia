-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_ratio_eq_segre_31c6215d843d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:31:30.206901+00:00
-- url     : https://prove2.me/submissions/4ea76634-80e1-44bb-bb00-62d14399a7e8

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_1b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageArith
import Definitions.hex_78.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegreArith
import Theorems.hex_f4.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_segreCoords_div_441841b7ab0e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SegreArithmetic
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SegreArithmetic
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : (k : K) → ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (k : K) (i : ι k) :
    y ⟨k, i⟩ / y ⟨k, c k⟩ =
      segreCoords y ⟨(), Function.update c k i⟩ / segreCoords y ⟨(), c⟩ := by
  rw [segreCoords_div, Finset.prod_eq_single k]
  · rw [Function.update_self]
  · intro j _ hj
    rw [Function.update_of_ne hj]
    exact div_self (hc j)
  · intro h
    exact absurd (Finset.mem_univ k) h
end GroundTheory.Heights₂.Heights.HilbertSamuel.SegreArithmetic
