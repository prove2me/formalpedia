-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.map_thP_pairMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:43:06.575058+00:00
-- url     : https://prove2.me/submissions/4910f3bc-0cdc-4f84-ae24-0da806b03877

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Theorems.hex_4c.hex_3d.Thm_Formalism_MainNotions_S_Pv_Frames_map_cA_haarLie
import Theorems.hex_1b.hex_f1.Thm_Formalism_MainNotions_S_Pv_Frames_map_cA_UW
import Theorems.hex_24.hex_c9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sFinite_haarLie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (L : LocBessel k r) : (pairMeas L).map (thP k r) = pairMeas L := by
  have := L.hμW.1.1
  have := L.hμW'.1.1
  have : SFinite L.μN := sFinite_haarLie _ _
  have mA := (continuous_cA (k := k) (r := r)).measurable
  unfold pairMeas thP
  rw [← Measure.map_prod_map _ _ (mA.prodMap mA) (mA.prodMap mA), ← Measure.map_prod_map _ _ mA mA,
    ← Measure.map_prod_map _ _ mA mA, map_cA_UW L.hμW.1, map_cA_UW L.hμW'.1]
  unfold LocBessel.μN
  rw [map_cA_haarLie]
end Formalism.MainNotions.S.Pv.Frames
