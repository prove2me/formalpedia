-- Prove2me | solution 1 for GlobalTheory.TuplePoint.valR_zpow_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:55:33.925933+00:00
-- url     : https://prove2.me/submissions/1dfbc65c-cb53-4aac-8aae-4329e67eca33

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_e6.hex_66.Thm_GlobalTheory_Points_valR_one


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
theorem _root_.solution (h : ⊤ ≤ η ⁻¹ᵁ U) (u : Γ(X, U)ˣ) (n : ℤ) :
    valR η U (u ^ n).val = valR η U u.val ^ n := by
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, valR_pow η U h]
  · have key := valR_mul η U h (u ^ (k + 1)).val ((u ^ (k + 1))⁻¹).val
    rw [Units.mul_inv, valR_one η U h] at key
    rw [zpow_negSucc, eq_inv_of_mul_eq_one_right key.symm, Units.val_pow_eq_pow_val,
      valR_pow η U h, zpow_negSucc]
end GlobalTheory.TuplePoint
