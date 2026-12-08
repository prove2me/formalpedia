-- Prove2me | solution 1 for GlobalTheory.LocIntw.isHeight_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:08:39.138494+00:00
-- url     : https://prove2.me/submissions/8361a2d7-f96d-4066-8c99-b2afd52f5794

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_29.hex_2a.Thm_GlobalTheory_LocIntw_hgtUp_ad_eq_of
import Theorems.hex_0e.hex_c0.Thm_GlobalTheory_LocIntw_exists_mul_adele
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_LocIntw_isHeight_iff
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
open Formalism.BasicNotions Formalism.L2.Theta Formalism.IndefR.Datum
variable (D : D7) (n : ℕ)
variable {D n}
namespace GlobalTheory.LocIntw
theorem _root_.solution {H : StdUnn.G D n → ℝ≥0} (h : StdUnn.IsHeight H) (g : StdUnn.G D n) : H g =
    (∏ w, hgtUp _ D.sp.cm.sig (StdUnn.Jst D n) (absEw D.host.F D.host.E w) (KUpArch _ _ w) (projArch _ _ w g)) *
      ∏ᶠ v, hgtUp _ D.sp.cm.sig (StdUnn.Jst D n) (absEv D.host.F D.host.E v) (KUpFin _ _ v) (proj _ _ v g) := by
  rw [isHeight_iff.1 h]
  exact hgtUp_ad_eq_of (isCMExt_host D) (exists_mul_adele D n) g
end GlobalTheory.LocIntw
