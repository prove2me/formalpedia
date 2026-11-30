-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockData___ofObjects_6910fe49e759
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:48:16.432715+00:00
-- url     : https://prove2.me/submissions/3b1ffb12-2b43-43de-ab32-5bf35970dc22

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Theorems.hex_51.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_div_chartPow_95de0a7ff9a8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
theorem _root_.solution (D : Heights.AddBlockData P) (c : (k : ι) → Fin (n k + 1))
    (j : Fin (D.size + 1)) : (ofObjects D).ξ c j = funFieldEquiv P (D.xi c j) := by
  show funFieldEquiv P (D.elt j) * chartPow P c (-D.deg) =
    funFieldEquiv P (D.elt j / P.chartPow c D.deg)
  rw [funFieldEquiv_div_chartPow]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
