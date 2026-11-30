-- Prove2me | solution 1 for LateralTheory.E.LeafHtpyAWPf.LeafHAWExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:47.15555+00:00
-- url     : https://prove2.me/submissions/419c7e93-c4ea-40c4-be5b-684041feb156

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
import Theorems.hex_a0.hex_43.Thm_LateralTheory_E_FreeSheafGeneratorLifts_ev_nat
import Theorems.hex_af.hex_7b.Thm_LateralTheory_E_FreeSheafGeneratorLifts_sub_nat
import Theorems.hex_08.hex_4c.Thm_LateralTheory_E_FreeSheafGeneratorLifts_exists_cochain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory.E.FreeSheafGeneratorLifts
namespace LateralTheory.E.LeafHtpyAWPf
theorem _root_.solution : LateralTheory.E.LeafHtpyAWPf.LeafHAWExists := by
  intro R _ I J K h hnat E n m k hk α β
  refine exists_cochain (fun N w hw U x => ∑ p : Fin (N + 1), (m * (p : ℕ)).negOnePow •
    h U (-((p : ℕ) : ℤ) + n) (-((N - p : ℕ) : ℤ) + m) w (by omega)
      (ev α p _ rfl U (x.sub 0 p (by omega))) (ev β (N - p) _ rfl U (x.sub p (N - p) (by omega)))) ?_
  intro N w hw V U g x
  show ((K.X w).obj.map g.op).hom _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Units.smul_def, map_zsmul, Units.smul_def, sub_nat, sub_nat, FreeSheafGeneratorLifts.ev_nat, FreeSheafGeneratorLifts.ev_nat, ← hnat]
end LateralTheory.E.LeafHtpyAWPf
