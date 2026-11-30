-- Prove2me | solution 1 for GlobalTheory.nonempty_gtAn_of_toric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:34.153966+00:00
-- url     : https://prove2.me/submissions/de595495-c6e5-4033-8173-d3cbd8e49084

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CardLeOfLinearIndependentTheta
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
namespace GlobalTheory
theorem _root_.solution {b : O →+* ℂ} (a : ArcIn D l β ℂ b) (X : Type) [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (hD : a.D₀ = ToricData.toricPre ℂ X fun _ => 1) : Nonempty (GtAn a) := by
  letI := H.starRing
  obtain @⟨D₀, mod, oa, nontriv, even, bimult, gen, w0, be, be_symm, be_pos, be_adj, be_dvd, eta, etaA, geom⟩ := a
  dsimp only at hD
  subst hD
  letI : Module (𝓞 E) X := mod
  have heven : ∀ x : X, (2 : ℤ) ∣ be x x := fun x => dvd_trans (dvd_mul_right 2 _) (be_dvd x x)
  have hadj : ∀ (r : 𝓞 E) (y x : X), be (r • y) x = be y (star r • x) := be_adj
  let A : AnArc (𝓞 E) := AnArc.ofForm (𝓞 E) X be be_symm be_pos hadj heven
  let q : A.X → (FractionRing ℂ)ˣ := fun _ => 1
  have hq : ∀ x, algebraMap (FractionRing ℂ) ℂ (q x) = A.psi x := fun x => by
    simp [q, A, AnArc.ofForm]
  have h : ∀ (r : 𝓞 E) (y z : A.X), ToricData.polar q (r • y) z = ToricData.polar q y (star r • z) :=
    fun _ _ _ => by simp [ToricData.polar, q]
  haveI : IsEmpty (Fin A.gB) := inferInstanceAs (IsEmpty (Fin 0))
  have hoa : oa = ToricData.toricOAct q (𝓞 E) h := by
    rcases oa with ⟨⟨⟨act, hom, one, mul, add⟩, rosati⟩, c_lin, tau_bal⟩
    have hact : act = (ToricData.toricOAct q (𝓞 E) h).onB.act := funext fun _ => toUnit_unique _ _
    subst hact
    rfl
  subst hoa
  exact ⟨{ toGtDict := ToricDict.dict A q hq h, be_eq := fun _ _ => rfl, sec := ToricDict.secFn A q hq h }⟩
end GlobalTheory
