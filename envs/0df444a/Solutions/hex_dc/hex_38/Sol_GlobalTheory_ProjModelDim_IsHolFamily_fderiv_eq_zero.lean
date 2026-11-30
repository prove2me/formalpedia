-- Prove2me | solution 1 for GlobalTheory.ProjModelDim.IsHolFamily.fderiv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:34:33.508817+00:00
-- url     : https://prove2.me/submissions/4ca303e0-eabe-436e-9120-df5ac40821f9

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
namespace GlobalTheory.ProjModelDim
section Deriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Scheme.{0}} {ex : E → (Sp ℂ ⟶ X)}
private theorem valAt'_resG {Y : Scheme.{0}} (x : Sp ℂ ⟶ Y) {U' V' : Y.Opens} (hle : V' ≤ U')
    (hx : ⊤ ≤ x ⁻¹ᵁ V') (g : Γ(Y, U')) :
    valAt' x V' (Y.presheaf.map (homOfLE hle).op g) = valAt' x U' g := by
  have hx' : ⊤ ≤ x ⁻¹ᵁ U' := hx.trans (fun p hp => hle hp)
  unfold valAt'
  rw [dif_pos hx, dif_pos hx']
  unfold valAt
  have key : Y.presheaf.map (homOfLE hle).op ≫ x.appLE V' ⊤ hx = x.appLE U' ⊤ hx' := by
    exact Scheme.Hom.map_appLE x _ _
  rw [← key]
  rfl
private theorem valAt'_ne_zero_of_isUnit {Y : Scheme.{0}} (x : Sp ℂ ⟶ Y) {W : Y.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ W)
    {g : Γ(Y, W)} (hg : IsUnit g) : valAt' x W g ≠ 0 := by
  unfold valAt'
  rw [dif_pos hx]
  unfold valAt
  exact ((hg.map (x.appLE W ⊤ hx).hom).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom).ne_zero
private theorem valAt'_mul' {Y : Scheme.{0}} (x : Sp ℂ ⟶ Y) (U : Y.Opens) (f f' : Γ(Y, U)) :
    valAt' x U (f * f') = valAt' x U f * valAt' x U f' := by
  unfold valAt'
  split_ifs with hx
  · unfold valAt
    simp only [map_mul]
  · simp
end Deriv
end GlobalTheory.ProjModelDim
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ProjModelDim
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Scheme.{0}} {ex : E → (Sp ℂ ⟶ X)}
namespace GlobalTheory.ProjModelDim
namespace IsHolFamily
theorem _root_.solution (h : IsHolFamily ex) {U V : X.Opens} (hU : IsAffineOpen U) {z ξ : E}
    (hz : ⊤ ≤ ex z ⁻¹ᵁ U) (hV : ⊤ ≤ ex z ⁻¹ᵁ V)
    (h0 : ∀ f : Γ(X, U), fderiv ℂ (fun w => valAt' (ex w) U f) z ξ = 0) (r : Γ(X, V)) :
    fderiv ℂ (fun w => valAt' (ex w) V r) z ξ = 0 := by
  have pt : Sp ℂ := by exact IsLocalRing.closedPoint ℂ
  have hxU : (ex z).base pt ∈ U := hz (show pt ∈ (⊤ : (Sp ℂ).Opens) from trivial)
  have hxV : (ex z).base pt ∈ V := hV (show pt ∈ (⊤ : (Sp ℂ).Opens) from trivial)
  obtain ⟨f, hfV, hfx⟩ := hU.exists_basicOpen_le (V := V) ⟨(ex z).base pt, hxV⟩ hxU
  letI := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have hloc := hU.isLocalization_basicOpen f
  obtain ⟨⟨a, s⟩, hq⟩ := IsLocalization.surj (Submonoid.powers f) (X.presheaf.map (homOfLE hfV).op r)
  have hsu : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen f) (s : Γ(X, U))) := IsLocalization.map_units _ s
  have hzD : ⊤ ≤ ex z ⁻¹ᵁ X.basicOpen f := by
    intro q _
    have hq1 : q = pt := Subsingleton.elim _ _
    subst hq1
    exact hfx
  have hSz : valAt' (ex z) U (s : Γ(X, U)) ≠ 0 := by
    rw [← valAt'_resG (ex z) (X.basicOpen_le f) hzD]
    exact valAt'_ne_zero_of_isUnit (ex z) hzD hsu
  have hev : (fun w => valAt' (ex w) V r * valAt' (ex w) U (s : Γ(X, U))) =ᶠ[𝓝 z]
      fun w => valAt' (ex w) U a := by
    filter_upwards [h.eventually hzD] with w hw
    rw [← valAt'_resG (ex w) hfV hw, ← valAt'_resG (ex w) (X.basicOpen_le f) hw,
      ← valAt'_resG (ex w) (X.basicOpen_le f) hw a, ← valAt'_mul']
    exact congrArg _ hq
  have hd : fderiv ℂ (fun w => valAt' (ex w) V r * valAt' (ex w) U (s : Γ(X, U))) z ξ =
      fderiv ℂ (fun w => valAt' (ex w) U a) z ξ := by
    rw [hev.fderiv_eq]
  rw [fderiv_fun_mul (h.differentiableAt hV r) (h.differentiableAt hz _)] at hd
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h0, mul_zero,
    zero_add] at hd
  exact (mul_eq_zero.mp hd).resolve_left hSz
end IsHolFamily
end GlobalTheory.ProjModelDim
