-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.homog_cMon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:13:51.97339+00:00
-- url     : https://prove2.me/submissions/d6d8c628-466a-4fbc-b422-9dc0990c913a

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Theorems.hex_99.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_zero_deg_one
import Theorems.hex_91.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_mul
import Theorems.hex_ce.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
namespace UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
private theorem homog_pow_lemma {a : MRing ι} {d : K → ℕ} (ha : IsMultiHomog a d) (n : ℕ) :
    IsMultiHomog (a ^ n) (n • d) := by
  induction n with
  | zero => simpa using (homog_zero_deg_one : IsMultiHomog (1 : MRing ι) (0 : K → ℕ))
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact homog_mul ih ha
private theorem homog_prod_lemma_2 [DecidableEq K] (c : ∀ k, ι k) (m : K → ℕ) (s : Finset K) :
    IsMultiHomog (∏ k ∈ s, (X ⟨k, c k⟩ : MRing ι) ^ m k) (∑ k ∈ s, m k • Pi.single k 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using (homog_zero_deg_one : IsMultiHomog (1 : MRing ι) (0 : K → ℕ))
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact homog_mul (homog_pow_lemma (homog_X ⟨k, c k⟩) (m k)) ih
end UnitChart
end GlobalTheory.CompanionTheory.Ar.Flat
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
theorem _root_.solution (c : ∀ k, ι k) (m : K → ℕ) : IsMultiHomog (cMon c m) m := by
  classical
  have h := homog_prod_lemma_2 c m Finset.univ
  have e : (∑ k ∈ Finset.univ, m k • Pi.single k 1 : K → ℕ) = m := by
    ext k'
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e] at h
  exact h
end GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
