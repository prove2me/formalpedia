-- Prove2me | solution 1 for GlobalTheory.TuplePoint.valR_linComb_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:03:48.277532+00:00
-- url     : https://prove2.me/submissions/e752acc5-d105-43ce-ab92-ba8a24441f96

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_TuplePoint_valR_res_unit
import Theorems.hex_8c.hex_10.Thm_GlobalTheory_TuplePoint_valR_pullU
import Theorems.hex_c8.hex_2a.Thm_GlobalTheory_TuplePoint_valR_zpow_unit
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}
variable (η : Sp L ⟶ X) {U V : X.Opens}
namespace GlobalTheory.TuplePoint
theorem _root_.solution (B : LB Y) (g : X ⟶ Y) (n : ℤ) (i j : PUnit → B.ι)
    (h : ⊤ ≤ η ⁻¹ᵁ (LB.wchart B (fun _ => g) i ⊓ LB.wchart B (fun _ => g) j)) :
    valR η (LB.wchart B (fun _ => g) i ⊓ LB.wchart B (fun _ => g) j)
        ((LB.LinComb B (K := PUnit) (fun _ => g) (fun _ => n)).g i j).val =
      valR (η ≫ g) _ (B.g (i PUnit.unit) (j PUnit.unit)).val ^ n := by
  rw [linComb_punit_g, valR_zpow_unit η h]
  congr 1
  exact (valR_res_unit η _ h _).trans
    (valR_pullU η g (B.U (i PUnit.unit) ⊓ B.U (j PUnit.unit)) (B.g (i PUnit.unit) (j PUnit.unit)))
end GlobalTheory.TuplePoint
