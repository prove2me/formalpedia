-- Prove2me | solution 1 for GlobalTheory.ZH.TestMap.exists_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:52:22.636198+00:00
-- url     : https://prove2.me/submissions/e7c6bdc8-d368-4937-9ed0-e455fce46ee8

import Mathlib
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByWeightZeroStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTestModelToClosure
import Theorems.hex_b8.hex_8a.Thm_GlobalTheory_ZH_TestMap_exists_mul_of_span_eq
import Theorems.hex_3c.hex_2d.Thm_GlobalTheory_ZH_TestMap_exists_of_eq_coe
import Theorems.hex_7b.hex_43.Thm_GlobalTheory_ZH_TestMap_isLocalHom_j
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestMap
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
variable {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
namespace GlobalTheory.ZH.TestMap
theorem _root_.solution {J : Type} [Fintype J] [DecidableEq J] {B b : Matrix J J (FractionRing u.V)} (hB : B.det ≠ 0)
    (h : Submodule.span (OO p) (Set.range (B.map (algebraMap _ (PadicAlgCl p)))) =
      Submodule.span (OO p) (Set.range (b.map (algebraMap _ (PadicAlgCl p))))) :
    b.det ≠ 0 ∧ ∃ m : Matrix J J u.V, IsUnit m.det ∧ B.map (algebraMap _ (PadicAlgCl p)) =
      (m.map fun a => (u.j a : PadicAlgCl p)) * b.map (algebraMap _ (PadicAlgCl p)) := by
  obtain ⟨m₁, h₁⟩ := exists_mul_of_span_eq h.le
  obtain ⟨m₂, h₂⟩ := exists_mul_of_span_eq h.ge
  set e := algebraMap (FractionRing u.V) (PadicAlgCl p)
  have hd : ∀ A : Matrix J J (FractionRing u.V), (A.map e).det = e A.det := fun A => (e.map_det A).symm
  have hd' : ∀ A : Matrix J J (OO p), (A.map (algebraMap _ (PadicAlgCl p))).det = (A.det : OO p) :=
    fun A => ((algebraMap (OO p) (PadicAlgCl p)).map_det A).symm
  have hB' : e B.det ≠ 0 := (map_ne_zero e).2 hB
  have e₁ := congrArg Matrix.det h₁
  have e₂ := congrArg Matrix.det h₂
  rw [Matrix.det_mul, hd, hd, hd'] at e₁ e₂
  have hb : b.det ≠ 0 := fun h0 => hB' (by rw [e₁, h0, map_zero, mul_zero])
  have hu : m₁.det * m₂.det = 1 := Subtype.ext (mul_right_cancel₀ hB' (by
    rw [Subring.coe_mul, _root_.mul_assoc, ← e₂, ← e₁]; simp))
  have h₃ : (B * b⁻¹).map e = m₁.map (algebraMap _ (PadicAlgCl p)) := by
    rw [Matrix.map_mul, h₁, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hb.isUnit,
      Matrix.map_one _ (map_zero e) (map_one e), Matrix.mul_one]
  have h₄ : ∀ i k, ∃ a : u.V, u.j a = m₁ i k := fun i k => by
    have e' : e ((B * b⁻¹) i k) = (m₁ i k : OO p) := congrFun (congrFun h₃ i) k
    obtain ⟨a, ha⟩ := exists_of_eq_coe u e'
    exact ⟨a, Subtype.ext ((congrArg e ha).trans e')⟩
  choose m hm using h₄
  have h₅ : (Matrix.of m).map u.j = m₁ := Matrix.ext hm
  refine ⟨hb, Matrix.of m, ?_, ?_⟩
  · refine (isLocalHom_j u).map_nonunit _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h₅]
    exact IsUnit.of_mul_eq_one _ hu
  · rw [h₁, ← h₅]
    rfl
end GlobalTheory.ZH.TestMap
