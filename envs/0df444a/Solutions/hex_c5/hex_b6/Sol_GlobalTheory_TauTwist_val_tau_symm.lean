-- Prove2me | solution 1 for GlobalTheory.TauTwist.val_tau_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:21:58.537556+00:00
-- url     : https://prove2.me/submissions/5d028203-7eb2-4c78-95e6-b38f8314353e

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising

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
variable {T : Over (Sp R)} (κ : T ⟶ TK R) {z : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L z J)
include hJ
namespace GlobalTheory.TauTwist
theorem _root_.solution (a b : D.X) : val (D.tau a b) κ.left z J = val (D.tau b a) κ.left z J := by
  rw [val_tau D a b _ hJ, val_tau D b a _ hJ, add_comm b a, mul_right_comm (val (D.psi (a + b)) _ z J)]
end GlobalTheory.TauTwist
