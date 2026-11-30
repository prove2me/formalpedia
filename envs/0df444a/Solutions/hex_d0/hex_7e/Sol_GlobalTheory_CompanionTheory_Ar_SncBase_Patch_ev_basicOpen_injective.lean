-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Patch.ev_basicOpen_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:35.450181+00:00
-- url     : https://prove2.me/submissions/32ccf7be-6c06-4a6f-9bcc-121924fae9c2

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
import Theorems.hex_fc.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_ev_res
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Patch
theorem _root_.solution (ξ : Sp Ω ⟶ X) {V : X.Opens} (hV : IsAffineOpen V) (g : Γ(X, V))
    (hη : genPt ξ ∈ X.basicOpen g) (hk : ∀ a, ev ξ V (X.basicOpen_le g hη) a = 0 → g * a = 0) :
    Function.Injective (ev ξ (X.basicOpen g) hη) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  haveI := hV.isLocalization_basicOpen g
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g x
  have hres : ∀ w : Γ(X, V), ev ξ (X.basicOpen g) hη (algebraMap Γ(X, V) Γ(X, X.basicOpen g) w) =
      ev ξ V (X.basicOpen_le g hη) w := fun w => ev_res ξ (X.basicOpen_le g) hη w
  have h1 : ev ξ V (X.basicOpen_le g hη) a = 0 := by
    rw [← hres, ← ha, map_mul, hx, zero_mul]
  have h2 := hk a h1
  have hu : IsUnit (algebraMap Γ(X, V) Γ(X, X.basicOpen g) g) := IsLocalization.Away.algebraMap_isUnit g
  have h3 : algebraMap Γ(X, V) Γ(X, X.basicOpen g) a = 0 := by
    have := congrArg (algebraMap Γ(X, V) Γ(X, X.basicOpen g)) h2
    rw [map_mul, map_zero] at this
    exact (hu.mul_right_eq_zero).1 this
  rw [h3] at ha
  exact ((hu.pow n).mul_left_eq_zero).1 (by simpa using ha)
end GlobalTheory.CompanionTheory.Ar.SncBase.Patch
