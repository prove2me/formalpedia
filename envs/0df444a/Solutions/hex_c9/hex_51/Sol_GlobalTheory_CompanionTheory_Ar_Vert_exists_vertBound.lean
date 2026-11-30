-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Vert.exists_vertBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:50:22.02259+00:00
-- url     : https://prove2.me/submissions/fe66be67-fdb3-45bc-a0d6-34c702bcb361

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Theorems.hex_5c.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Vert_charZero_of_horizontal
import Theorems.hex_5b.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Vert_ne_zero_of_genUnit
import Theorems.hex_33.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Vert_chart_mem
import Theorems.hex_84.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Vert_mem_chartLatNm_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
namespace GlobalTheory.CompanionTheory.Ar.Vert
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (d : ℕ), IsArithVar (mCoordIdeal y) d → Birational y →
    ∀ (a : K → ℤ) (u : Ω), GenUnit y a u → ∃ c : ℝ, VertBound y a u c := by
  intro K _ ι _ Ω _ y d hA _ a u H
  classical
  have hu := ne_zero_of_genUnit hA H
  obtain ⟨-, ⟨-, hS, -⟩, hH, -⟩ := hA
  haveI := charZero_of_horizontal y hH
  have hn : ∀ c : ∀ k, ι k, ∃ n : ℕ, 0 < n ∧ ((∀ k, y ⟨k, c k⟩ ≠ 0) →
      (n : Ω) * (u * ∏ k, y ⟨k, c k⟩ ^ (-(a k))) ∈ chartRingZ y c ∧
      (n : Ω) * (u * ∏ k, y ⟨k, c k⟩ ^ (-(a k)))⁻¹ ∈ chartRingZ y c) := by
    intro c
    by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
    · obtain ⟨⟨n₁, p₁, h₁⟩, ⟨n₂, p₂, h₂⟩⟩ := chart_mem y hS hu H c hc
      refine ⟨n₁ * n₂, Nat.mul_pos p₁ p₂, fun _ => ⟨?_, ?_⟩⟩
      · have h := (chartRingZ y c).mul_mem (natCast_mem (chartRingZ y c) n₂) h₁
        convert h using 1
        push_cast
        ring
      · have h := (chartRingZ y c).mul_mem (natCast_mem (chartRingZ y c) n₁) h₂
        convert h using 1
        push_cast
        ring
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose n hn0 hn using hn
  have hm0 : 0 < ∏ c, n c := Finset.prod_pos fun c _ => hn0 c
  have hdiv : ∀ c, ∃ r : ℕ, ∏ c, n c = n c * r := fun c => Finset.dvd_prod_of_mem n (Finset.mem_univ c)
  refine ⟨Real.log (∏ c, n c : ℕ), hu, 1, ∏ c, n c, one_pos, hm0, by simp, ?_, ?_⟩
  · refine mem_chartLatNm_one fun c hc => ?_
    obtain ⟨r, hr⟩ := hdiv c
    have h := (chartRingZ y c).mul_mem (natCast_mem (chartRingZ y c) r) (hn c hc).1
    rw [hr]
    convert h using 1
    push_cast
    ring
  · refine mem_chartLatNm_one fun c hc => ?_
    obtain ⟨r, hr⟩ := hdiv c
    have h := (chartRingZ y c).mul_mem (natCast_mem (chartRingZ y c) r) (hn c hc).2
    rw [hr]
    convert h using 1
    have e : ∏ k, y ⟨k, c k⟩ ^ (-((-a) k)) = (∏ k, y ⟨k, c k⟩ ^ (-(a k)))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [zpow_neg]
    rw [e, mul_inv]
    push_cast
    ring
end GlobalTheory.CompanionTheory.Ar.Vert
