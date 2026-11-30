-- Prove2me | solution 1 for GlobalTheory.DimCut.exists_ltSeries_of_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:55:39.27209+00:00
-- url     : https://prove2.me/submissions/6262ab0d-cef6-45f2-ae11-f7714fc7a37b

import Mathlib
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
open GlobalTheory GlobalTheory.DimCut
namespace GlobalTheory.DimCut
theorem _root_.solution {R α : Type*} [CommRing R] [IsNoetherianRing R] [Preorder α]
    (φ : PrimeSpectrum R → α) (hφ : ∀ a b, φ b ≤ φ a ↔ a ≤ b) (p : LTSeries α) (P : Fin (p.length + 1) → PrimeSpectrum R)
    (hP : ∀ i, φ (P i) = p i) (g : R) (hg : g ∈ (P 0).asIdeal) (hp : p.length ≠ 0) :
    ∃ (q : LTSeries α) (a : PrimeSpectrum R), q.length + 1 = p.length ∧ q.last = φ a ∧ q.last ≤ p.last ∧
      g ∈ a.asIdeal := by
  have hlt : ∀ a b, φ b < φ a ↔ a < b := fun a b => by simp only [lt_iff_le_not_ge, hφ]
  let P' : LTSeries (PrimeSpectrum R) := LTSeries.mk p.length (fun i => P i.rev) fun i j hij => by
    rw [← hlt, hP, hP]
    exact p.strictMono (Fin.rev_lt_rev.2 hij)
  have hl : P'.last = P 0 := congrArg P (Fin.rev_last _)
  have hh : P'.head = P (Fin.last _) := congrArg P (Fin.rev_zero _)
  obtain ⟨q, hq, hlen, hhead, -⟩ := PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last P' (hl ▸ hg)
  have hlen' : p.length = q.length := hlen
  let q' : LTSeries α := LTSeries.mk (q.length - 1) (fun i => φ (q ⟨q.length - i, by omega⟩)) fun i j hij => by
    rw [hlt]
    refine q.strictMono ?_
    have := j.2
    have : (i : ℕ) < j := hij
    simp only [Fin.mk_lt_mk]
    omega
  have e : q'.last = φ (q 1) := by
    refine congrArg φ (congrArg q (Fin.ext ?_))
    have : 1 % (q.length + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_last, Fin.coe_ofNat_eq_mod, this]
    change q.length - (q.length - 1) = 1
    omega
  refine ⟨q', q 1, ?_, e, ?_, hq⟩
  · change q.length - 1 + 1 = _
    omega
  · rw [e, show p.last = φ q.head by rw [← hhead, hh, hP]; rfl, hφ]
    exact q.head_le _
end GlobalTheory.DimCut
