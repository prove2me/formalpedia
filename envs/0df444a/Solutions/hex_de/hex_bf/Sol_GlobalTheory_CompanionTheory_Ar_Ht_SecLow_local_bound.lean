-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.SecLow.local_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:21:56.221124+00:00
-- url     : https://prove2.me/submissions/c6f8edfb-75f9-41f4-976b-78fb6d4e7bb4

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Theorems.hex_bf.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_value_mem
import Theorems.hex_0d.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_mem_placeRing
import Theorems.hex_9e.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_hasVal_mul_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Ht.SecLow
theorem _root_.solution (v : FinitePlace L) (y : (Σ k, ι k) → Ω) (a : K → ℤ) (u : Ω) (q m : ℕ) (hm : 0 < m)
    (hu : (m : Ω) * u ^ q ∈ chartLatNm y a q) (w : (Σ k, ι k) → L) (hw : w ∈ ptsOver L (mCoordIdeal y))
    {val : L} (hval : val ≠ 0) (hv : HasVal y a u w val) :
    Real.log (v (m : L)) + q * Real.log (v val) ≤
      q * ∑ k, (a k : ℝ) * Real.log (⨆ i, v (w ⟨k, i⟩)) := by
  have hne : ∀ k, Nonempty (ι k) := fun k => let ⟨i, _⟩ := hw.1 k; ⟨i⟩
  have hmax : ∀ k, ∃ c : ι k, ∀ i, v (w ⟨k, i⟩) ≤ v (w ⟨k, c⟩) := fun k => by
    haveI := hne k
    exact Finite.exists_max fun i => v (w ⟨k, i⟩)
  choose c hc using hmax
  have hzc : ∀ k, w ⟨k, c k⟩ ≠ 0 := by
    intro k h0
    obtain ⟨i, hi⟩ := hw.1 k
    have h1 := hc k i
    rw [h0, map_zero] at h1
    exact absurd h1 (not_le.2 (FinitePlace.pos_iff.2 hi))
  have hpos : ∀ k, 0 < v (w ⟨k, c k⟩) := fun k => FinitePlace.pos_iff.2 (hzc k)
  have hsup : ∀ k, (⨆ i, v (w ⟨k, i⟩)) = v (w ⟨k, c k⟩) := fun k => by
    haveI := hne k
    exact le_antisymm (ciSup_le (hc k)) (le_ciSup (f := fun i => v (w ⟨k, i⟩)) (Set.finite_range _).bddAbove (c k))
  have hO : ∀ p : Σ k, ι k, w p / w ⟨p.1, c p.1⟩ ∈ placeRing v := by
    rintro ⟨k, i⟩
    rw [mem_placeRing, map_div₀]
    exact div_le_one_of_le₀ (hc k i) (hpos k).le
  have hmem := value_mem (placeRing v) y a q _ hu w hw c hzc hO (hasVal_mul_pow y a u q m w hv)
  rw [mem_placeRing, map_mul, map_mul, map_pow, map_prod] at hmem
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hmp : 0 < v (m : L) := FinitePlace.pos_iff.2 hm0
  have hvp : 0 < v val := FinitePlace.pos_iff.2 hval
  have hprodpos : ∀ k ∈ Finset.univ, v (w ⟨k, c k⟩ ^ (-((q : ℤ) * a k))) ≠ 0 := fun k _ => by
    rw [map_zpow₀]
    exact (zpow_pos (hpos k) _).ne'
  have hprod : 0 < ∏ k, v (w ⟨k, c k⟩ ^ (-((q : ℤ) * a k))) :=
    Finset.prod_pos fun k hk => lt_of_le_of_ne (apply_nonneg v _) (hprodpos k hk).symm
  have hlog := Real.log_nonpos (mul_pos (mul_pos hmp (pow_pos hvp q)) hprod).le hmem
  rw [Real.log_mul (mul_pos hmp (pow_pos hvp q)).ne' hprod.ne', Real.log_mul hmp.ne' (pow_pos hvp q).ne',
    Real.log_pow, Real.log_prod hprodpos] at hlog
  have hsum : ∑ k, Real.log (v (w ⟨k, c k⟩ ^ (-((q : ℤ) * a k)))) =
      -(q * ∑ k, (a k : ℝ) * Real.log (⨆ i, v (w ⟨k, i⟩))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zpow₀, Real.log_zpow, hsup k]
    push_cast
    ring
  rw [hsum] at hlog
  linarith
end GlobalTheory.CompanionTheory.Ar.Ht.SecLow
