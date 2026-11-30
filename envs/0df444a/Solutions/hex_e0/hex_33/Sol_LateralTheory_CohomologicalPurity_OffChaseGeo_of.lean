-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.OffChaseGeo_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:12:53.691032+00:00
-- url     : https://prove2.me/submissions/a44a7739-9336-462f-b688-13fdd69fee50

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Theorems.hex_bd.hex_d6.Thm_LateralTheory_CohomologicalPurity_chase_abs
import Theorems.hex_6f.hex_08.Thm_LateralTheory_CohomologicalPurity_conA_comp
import Theorems.hex_83.hex_12.Thm_LateralTheory_CohomologicalPurity_conB_comp
import Theorems.hex_41.hex_4b.Thm_LateralTheory_CohomologicalPurity_conAB
import Theorems.hex_2a.hex_d3.Thm_LateralTheory_CohomologicalPurity_contR_A
import Theorems.hex_d3.hex_83.Thm_LateralTheory_CohomologicalPurity_opn_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hAL : OCG_AL) (hBL : OCG_BL) (hBR : OCG_BR) : OffChaseGeo := by
  intro hS5 hR5 bd exc q A B _ _ φ I1 I2 _ J _ _ D s t hc he i h1 h2 h12 n
  exact hBR q φ I1 I2 J D s t hc he n i
    (chase_abs hS5 hR5 bd q (sysA I1 I2 D s) (sysB I1 I2 D s) (limA φ I1 I2) (limB φ I1 I2)
      (conA φ I1 I2 D s t he) (conB φ I1 I2 D s t he) (conA_comp φ I1 I2 D s t he) (conB_comp φ I1 I2 D s t he)
      (fun _ => opn_mono _) (fun _ => opn_mono _) (opn_mono _) (opn_mono _) (excAB I1 I2 D s)
      (excMap (off B (I1.map φ)) (off B (I2.map φ))) (conAB φ I1 I2 D s t he)
      (fun j => exc q _ _ _) (exc q _ _ _) i
      (fun m => hAL q φ I1 I2 J D s t hc he m i (h12 m))
      (fun m => contR_A q φ I1 I2 D s t he m i (h2 m))
      (fun m => hBL q φ I1 I2 J D s t hc he m i (h1 m)) n)
end LateralTheory.CohomologicalPurity
