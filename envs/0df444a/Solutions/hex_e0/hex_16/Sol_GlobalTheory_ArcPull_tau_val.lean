-- Prove2me | solution 1 for GlobalTheory.ArcPull.tau_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:33.768262+00:00
-- url     : https://prove2.me/submissions/41847748-2608-4560-9247-0d1ac01988b2

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Theorems.hex_45.hex_de.Thm_GlobalTheory_ArcPull_psi_val
import Theorems.hex_23.hex_8a.Thm_GlobalTheory_ArcPull_rig_val
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_TauPull_val_tau
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {Z : Scheme.{0}} (r : Z ⟶ (TK R).left) (r' : Z ⟶ (TK R').left)
  (hr : r' ≫ jK R' ≫ spMap φ = r ≫ jK R) {z : Z} {J : (Z ⟶ D.P.A.left) → D.P.L.ι} {J' : (Z ⟶ D'.P.A.left) → D'.P.L.ι}
  (hJ : Good D.P.L z J) (hJ' : Good D'.P.L z J')
include hr hJ hJ'
namespace GlobalTheory.ArcPull
theorem _root_.solution (a b : D'.X) : val (D.tau (hD.xe a) (hD.xe b)) r z J =
    (om hD.w z J J' (r' ≫ D'.xK (a + b)))⁻¹ * om hD.w z J J' (r' ≫ D'.xK a) * om hD.w z J J' (r' ≫ D'.xK b) *
      (om hD.w z J J' (r' ≫ (1 : TK R' ⟶ D'.P.A).left))⁻¹ * val (D'.tau a b) r' z J' := by
  rw [TauPull.val_tau r hJ, TauPull.val_tau r' hJ', ← map_add, psi_val hD r r' hr hJ hJ', psi_val hD r r' hr hJ hJ',
    psi_val hD r r' hr hJ hJ', rig_val hD r r' hr hJ hJ']
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.ArcPull
