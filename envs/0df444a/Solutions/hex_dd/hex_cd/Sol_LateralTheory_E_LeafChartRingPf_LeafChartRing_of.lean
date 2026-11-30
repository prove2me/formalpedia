-- Prove2me | solution 1 for LateralTheory.E.LeafChartRingPf.LeafChartRing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:34:35.131607+00:00
-- url     : https://prove2.me/submissions/692ddda1-cc1b-4cb7-9508-abb199f2d472

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Theorems.hex_dd.hex_af.Thm_LateralTheory_E_LeafChartRingPf_varIdeal_coordMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafChartRingPf
open MvPolynomial
namespace LateralTheory.E.LeafChartRingPf
theorem _root_.solution (hC : LeafCoords) (hJ : LeafJacobian) : LateralTheory.E.t_E6Cut.LeafChartRing := by
  intro d e A B _ _ _ I hB hBI P hP hIP
  obtain ⟨g, hg, t, y, hI, hli, hsp⟩ := hC d e A B I hB hBI P hP hIP
  refine ⟨g, hg, MvPolynomial (Fin e) A, inferInstance, coordMap (A := A) g y t,
    hJ d e A B (e + d) hB g t y hli hsp, ?_⟩
  rw [varIdeal_coordMap, hI]
end LateralTheory.E.LeafChartRingPf
