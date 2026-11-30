-- Prove2me | solution 1 for GlobalTheory.TauTwist.val_tau_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:15:20.22106+00:00
-- url     : https://prove2.me/submissions/c4c21a4e-cb2f-4107-9f35-b9f5e19161c2

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Theorems.hex_c5.hex_b6.Thm_GlobalTheory_TauTwist_val_tau_symm
import Theorems.hex_01.hex_12.Thm_GlobalTheory_TauTwist_val_tau_nsmul
import Theorems.hex_24.hex_78.Thm_GlobalTheory_TauTwist_val_canK
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {n : ℕ} (hc : ∀ y, D.c y ^ n = 1)
include hc
namespace GlobalTheory.TauTwist
theorem _root_.solution (hB : D.TauBimult) (a b : D.X) {T : Over (Sp R)} (κ : T ⟶ TK R) {z : T.left} {J}
    (hJ : Good D.P.L z J) :
    val (D.tau a b) κ.left z J ^ n ^ 2 = val (D.tau (n • a) (n • b)) κ.left z J * val (canK hc a b) κ.left z J := by
  have C : IsCub (th D (T := T) z J) := isCub_cubV D.cub hJ
  have e := val_tau_nsmul κ hJ hB n b (n • a)
  rw [cPoint_nsmul_eq_one hc, C.N_one, _root_.mul_one, val_tau_symm κ hJ, val_tau_symm κ hJ b] at e
  rw [val_canK hc a b κ hJ, e, ← mul_pow, val_tau_nsmul κ hJ hB, ← pow_mul, sq]
end GlobalTheory.TauTwist
