-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ArchBd.section_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:14:55.377265+00:00
-- url     : https://prove2.me/submissions/6424ec08-f9ed-4f50-9701-8c2e68767418

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound
import Theorems.hex_47.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_prod_zpow_mul
import Theorems.hex_ab.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_chart_bound
import Theorems.hex_a2.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_exists_lower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (d : ℕ), IsArithVar (mCoordIdeal y) d → Birational y → ∀ (A : HermLine ι) (q m : ℕ) (u : Ω), IsSmoothHerm A → 0 < q → 0 < m → (m : Ω) * u ^ q ∈ chartLatNm y A.a q → ∃ C : ℝ, ∀ z ∈ ptsOver ℂ (mCoordIdeal y), ∀ val : ℂ, HasVal y A.a u z val → ‖val‖ ≤ Real.exp C * A.h z := by
  intro K _ ι _ Ω _ y d _ _ A q m u hA hq hm hu
  obtain ⟨δ, hδ, hlow⟩ := exists_lower A hA
  have hc : ∀ c : ∀ k, ι k, ∃ B : ℝ, 0 ≤ B ∧ ((∀ k, y ⟨k, c k⟩ ≠ 0) →
      ∀ z : (Σ k, ι k) → ℂ, (∀ k, z ⟨k, c k⟩ ≠ 0) → (∀ p, ‖z p‖ ≤ ‖z ⟨p.1, c p.1⟩‖) →
      (∀ f ∈ mCoordIdeal y, aeval z f = 0) → ∀ val : ℂ, HasVal y A.a u z val →
        ‖(m : ℂ) * val ^ q * ∏ k, z ⟨k, c k⟩ ^ (-((q : ℤ) * A.a k))‖ ≤ B) := by
    intro c
    by_cases h : ∀ k, y ⟨k, c k⟩ ≠ 0
    · obtain ⟨B, h0, hB⟩ := chart_bound y A.a q m u c h (hu c h)
      exact ⟨B, h0, fun _ => hB⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose B hB0 hB using hc
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  have hM' : ∀ c, B c ≤ 1 + |M| := fun c =>
    (hM ⟨c, rfl⟩).trans ((le_abs_self M).trans (by linarith))
  have hpos : 0 < 1 + |M| := by positivity
  refine ⟨Real.log ((1 + |M|) / δ), fun z hz val hv => ?_⟩
  rw [Real.exp_log (div_pos hpos hδ)]
  have hmax : ∀ k, ∃ i, (∀ j, ‖z ⟨k, j⟩‖ ≤ ‖z ⟨k, i⟩‖) ∧ z ⟨k, i⟩ ≠ 0 := by
    intro k
    obtain ⟨i₀, hi₀⟩ := hz.1 k
    haveI : Nonempty (ι k) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => ‖z ⟨k, j⟩‖
    refine ⟨i, hi, fun h0 => hi₀ ?_⟩
    have := hi i₀
    simpa [h0] using this
  choose c hcm hc0 using hmax
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
    intro k h0
    have hX : (X ⟨k, c k⟩ : MRing ι) ∈ mCoordIdeal y := by
      rw [mCoordIdeal, RingHom.mem_ker, mConeMap, aeval_X, h0]
      simp
    have := hz.2 _ hX
    rw [aeval_X] at this
    exact hc0 k this
  have hb := hB c hy z hc0 (fun p => hcm p.1 p.2) hz.2 val hv
  let τ : K → ℂ := fun k => (z ⟨k, c k⟩)⁻¹
  have hτ : ∀ k, τ k ≠ 0 := fun k => inv_ne_zero (hc0 k)
  have hsm := A.smul τ z hτ
  set e : ℝ := ∏ k, ‖τ k‖ ^ A.a k with he
  have hepos : 0 < e := Finset.prod_pos fun k _ => zpow_pos (norm_pos_iff.2 (hτ k)) _
  have hlo : δ ≤ e * A.h z := by
    rw [← hsm]
    refine hlow _ (fun p => ?_) fun k => ⟨c k, ?_⟩
    · have h0 : ‖z ⟨p.1, c p.1⟩‖ ≠ 0 := norm_ne_zero_iff.2 (hc0 p.1)
      simp only [τ, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.2 (hc0 p.1)), mul_one]
      exact hcm p.1 p.2
    · simp only [τ, norm_mul, norm_inv]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hc0 k))
  have hE : ‖∏ k, z ⟨k, c k⟩ ^ (-((q : ℤ) * A.a k))‖ = e ^ q := by
    rw [prod_zpow_mul (fun k => z ⟨k, c k⟩), norm_pow, norm_prod, he]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [τ, norm_zpow, norm_inv, inv_zpow']
  have hb' : (m : ℝ) * (‖val‖ * e) ^ q ≤ 1 + |M| := by
    refine le_trans (le_of_eq ?_) (hb.trans (hM' c))
    rw [norm_mul, norm_mul, norm_pow, hE, Complex.norm_natCast, mul_pow]
    ring
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnn : 0 ≤ (‖val‖ * e) ^ q := by positivity
  have hb2 : (‖val‖ * e) ^ q ≤ (1 + |M|) ^ q := by
    have h1 : (1 : ℝ) ≤ 1 + |M| := by linarith [abs_nonneg M]
    calc (‖val‖ * e) ^ q ≤ (m : ℝ) * (‖val‖ * e) ^ q := le_mul_of_one_le_left hnn hm1
      _ ≤ 1 + |M| := hb'
      _ ≤ (1 + |M|) ^ q := le_self_pow₀ h1 hq.ne'
  have hb3 : ‖val‖ * e ≤ 1 + |M| :=
    (pow_le_pow_iff_left₀ (by positivity) hpos.le hq.ne').1 hb2
  have hAz : 0 < A.h z := A.pos z hz.1
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  calc ‖val‖ * δ ≤ ‖val‖ * (e * A.h z) := mul_le_mul_of_nonneg_left hlo (norm_nonneg _)
    _ = (‖val‖ * e) * A.h z := by ring
    _ ≤ (1 + |M|) * A.h z := mul_le_mul_of_nonneg_right hb3 hAz.le
end GlobalTheory.CompanionTheory.Ar.ArchBd
