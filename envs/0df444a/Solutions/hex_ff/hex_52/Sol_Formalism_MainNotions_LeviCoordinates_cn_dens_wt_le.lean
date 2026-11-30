-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_dens_wt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:55.55999+00:00
-- url     : https://prove2.me/submissions/986ead29-c9c0-4686-aa95-60022a6ba3ac

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_d3.hex_5d.Thm_Formalism_MainNotions_LeviCoordinates_cn_wt_nonneg
import Theorems.hex_6b.hex_b9.Thm_Formalism_MainNotions_LeviCoordinates_cn_hT_of_mem
import Theorems.hex_2d.hex_c4.Thm_Formalism_MainNotions_LeviCoordinates_cn_dens_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) :
    cn_dens j n0 f t * cn_wt j f t ≤ ∏ x, cn_hT f n0 (j x) (t x) := by
  have e1 : ∏ x, cn_hT f n0 (j x) (t x) = (∏ x, t x ^ (2 * j x * n0 * f)) * cn_wt j f t := by
    unfold cn_wt
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => cn_hT_of_mem f n0 (j x) (ht.2 x).1 (ht.2 x).2
  rw [e1]
  exact mul_le_mul_of_nonneg_right (cn_dens_le j n0 f ht) (cn_wt_nonneg j f ht)
end Formalism.MainNotions.LeviCoordinates
