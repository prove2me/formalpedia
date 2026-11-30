-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isLatData_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:34.166923+00:00
-- url     : https://prove2.me/submissions/19484151-dd7f-47af-9958-c46ce4de7e3a

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Theorems.hex_9e.hex_7e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EllipticFibrePrincipalData_im_mul_form_pos
import Theorems.hex_fd.hex_47.Thm_GlobalTheory_PureType_lat_eq_top
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
theorem _root_.solution {D D₂ : Datum H} (h₁ : D.p = 1 ∧ D.q = 0) (h₂ : D₂.p = 0 ∧ D₂.q = 1) {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} (hty : IsTypeFn H 1 0 ty) (hP : IsPeriod D ty Pe) :
    IsLatData D D₂ D (p := 1) (q := 0) (fun _ => LinearMap.id) Fin.elim0 (fun _ => 1) Fin.elim0 1 where
  sig₁ := h₁
  sig₂ := h₂
  sig := h₁
  inj x y h := Prod.ext (funext fun j => by rw [Subsingleton.elim j 0]; simpa using h) (Subsingleton.elim _ _)
  span z := ⟨1, one_pos, fun _ => z, Fin.elim0, by simp⟩
  orth _ j := j.elim0
  pos x hx := by
    simpa using im_mul_form_pos hP H.sqrt_neg_disc_sq (a := x 0) (by rw [PureType.lat_eq_top hP hty]; trivial)
      fun h => hx (funext fun j => by rw [Subsingleton.elim j 0]; exact h)
  neg y hy := (hy (Subsingleton.elim _ _)).elim
  LocFacts₂ _ x y := by simp
  formM j := j.elim0
  boundP _ τ := by simp
  boundM j := j.elim0
end GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
