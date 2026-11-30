-- Prove2me | solution 1 for GlobalTheory.ArcQ.Isolate.exists_form_isolating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:43:19.832241+00:00
-- url     : https://prove2.me/submissions/9fee319f-5843-416b-8ed3-12b356f3a25a

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
import Definitions.hex_bc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntEqOfWeightedSumEqWithSmallErrors
import Theorems.hex_e3.hex_3d.Thm_GlobalTheory_ArcQ_Isolate_trace_re
import Theorems.hex_aa.hex_42.Thm_GlobalTheory_ArcQ_Isolate_eq_zero_of_trace
import Theorems.hex_a9.hex_9f.Thm_GlobalTheory_ArcQ_Isolate_exists_den
import Theorems.hex_d8.hex_3c.Thm_GlobalTheory_ArcQ_Isolate_trace_pairE
import Theorems.hex_3b.hex_5a.Thm_GlobalTheory_ArcQ_Isolate_pairE_add
import Theorems.hex_6c.hex_6c.Thm_GlobalTheory_ArcQ_Isolate_pairE_smul
import Theorems.hex_d4.hex_4c.Thm_GlobalTheory_ArcQ_Isolate_pairE_zsmul
import Theorems.hex_99.hex_6e.Thm_GlobalTheory_ArcQ_Isolate_pairE_ne_zero
import Theorems.hex_d6.hex_c5.Thm_P2M_GlobalTheory_ArcQ_Isolate_cc_mul__1ab32d8497cf
import Theorems.hex_29.hex_82.Thm_P2M_GlobalTheory_ArcQ_Isolate_cc_add__e427fd27f7cd
import Theorems.hex_55.hex_66.Thm_GlobalTheory_ArcQ_Isolate_cc_int
import Theorems.hex_44.hex_64.Thm_GlobalTheory_ArcQ_Isolate_cc_nat
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_ArcQ_Isolate_cc_two
import Theorems.hex_8f.hex_3a.Thm_P2M_GlobalTheory_ArcQ_Isolate_cc_cc__a20ab0959a70
import Theorems.hex_17.hex_7e.Thm_GlobalTheory_ArcQ_Isolate_emb_cc
import Theorems.hex_10.hex_61.Thm_GlobalTheory_ArcQ_Isolate_trace_cc
import Theorems.hex_55.hex_7d.Thm_GlobalTheory_ArcQ_Isolate_cc_integral
import Theorems.hex_a7.hex_d0.Thm_GlobalTheory_ArcQ_Isolate_exists_isolating
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.Isolate
namespace GlobalTheory.ArcQ.Isolate
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite ℤ X] [Module.Free ℤ X] (ξ : Module.Dual ℤ X) (N : ℕ) (ν₀ : E), ξ ≠ 0 → Module.finrank (𝓞 E) X = 1 → 0 < N → cc ν₀ = ν₀ → (∀ τ : E →+* ℂ, 0 ≤ (τ ν₀).re) → (∀ s, LevelPar ξ N s → ∃ m : ℤ, Algebra.trace ℚ E (ν₀ * s) = m) → ∃ (be : LinearMap.BilinForm ℤ X) (s : E) (jj : ℤ), IsBePar ξ be s ∧ (∀ x y, be x y = be y x) ∧ (∀ x, x ≠ 0 → 0 < be x x) ∧ (∀ x y, (2 * N : ℤ) ∣ be x y) ∧ BetaAt ξ N be ν₀ jj := by
  intro E _ _ _ X _ _ _ _ ξ N ν₀ hξ h1 hN hc hpos hint
  obtain ⟨D, hD, hden⟩ := exists_den (E := E)
  set p : X → E := GlobalTheory.ArcQ.pairE (E := E) ξ with hp
  have hq : ∀ y, IsIntegral ℤ ((D : E) * cc (p y)) := by
    intro y
    have := cc_integral (hden (p y) fun a => ⟨_, trace_pairE ξ y a⟩)
    rwa [cc_mul', cc_nat] at this
  have hval : ∀ (t : 𝓞 E) (x y : X), ∃ m : ℤ,
      Algebra.trace ℚ E (2 * ((N * D : E) * t) * p x * cc (p y)) = 2 * N * m := by
    intro t x y
    refine ⟨ξ ((t * ⟨_, hq y⟩ : 𝓞 E) • x), ?_⟩
    rw [← trace_pairE]
    have : 2 * ((N * D : E) * t) * p x * cc (p y) = (2 * N : ℚ) • (p x * ((t : E) * (D * cc (p y)))) := by
      simp [Algebra.smul_def]; ring
    rw [this, map_smul, smul_eq_mul]
    rfl
  have hreal : ∀ t : 𝓞 E, cc (t : E) = t → cc ((N * D : E) * t) = (N * D : E) * t := by
    intro t ht
    rw [cc_mul', cc_mul', cc_nat, cc_nat, ht]
  have hlev : ∀ t : 𝓞 E, cc (t : E) = t → LevelPar ξ N ((N * D : E) * t) := by
    intro t ht
    refine ⟨hreal t ht, fun x y => ?_⟩
    obtain ⟨m, hm⟩ := hval t x y
    exact ⟨2 * m, by rw [hm]; push_cast; ring⟩
  have hfreq : ∀ ν : E, cc ν = ν → (∀ τ : E →+* ℂ, 0 ≤ (τ ν).re) →
      (∀ s, LevelPar ξ N s → ∃ m : ℤ, Algebra.trace ℚ E (ν * s) = m) → Freq (ν * (N * D)) := by
    intro ν a b c
    refine ⟨by rw [cc_mul', cc_mul', cc_nat, cc_nat, a], fun τ => ?_, fun t ht => ?_⟩
    · have : (τ (ν * (N * D))).re = (τ ν).re * (N * D) := by simp
      rw [this]
      exact mul_nonneg (b τ) (by positivity)
    · rw [mul_assoc]; exact c _ (hlev t ht)
  obtain ⟨u, hu, hupos, huniq⟩ := exists_isolating _ (hfreq ν₀ hc hpos hint)
  set s : E := (N * D : E) * u with hs
  choose m hm using hval u
  let f : X → X → ℤ := fun x y => 2 * N * m x y
  have hf : ∀ x y, Algebra.trace ℚ E (2 * s * p x * cc (p y)) = (f x y : ℚ) := by
    intro x y; rw [hm]; simp [f]
  let be : LinearMap.BilinForm ℤ X := LinearMap.mk₂ ℤ f
    (fun x x' y => by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, ← hf, ← hf, ← hf, hp, pairE_add, ← map_add]; congr 1; ring)
    (fun n x y => by
      apply Int.cast_injective (α := ℚ)
      rw [smul_eq_mul, Int.cast_mul n, ← hf, ← hf, hp, pairE_zsmul, ← zsmul_eq_mul (Algebra.trace ℚ E _) n, ← map_zsmul]
      congr 1; rw [zsmul_eq_mul]; ring)
    (fun x y y' => by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, ← hf, ← hf, ← hf, hp, pairE_add, cc_add', ← map_add]; congr 1; ring)
    (fun n x y => by
      apply Int.cast_injective (α := ℚ)
      rw [smul_eq_mul, Int.cast_mul n, ← hf, ← hf, hp, pairE_zsmul, cc_mul', cc_int,
        ← zsmul_eq_mul (Algebra.trace ℚ E _) n, ← map_zsmul]
      congr 1; rw [zsmul_eq_mul]; ring)
  have hbe : ∀ x y, be x y = f x y := fun _ _ => rfl
  obtain ⟨jj, hjj⟩ := hint s (hlev u hu)
  have hND : (0 : ℝ) < N * D := by positivity
  have hND' : (N * D : E) ≠ 0 := by exact_mod_cast (Nat.mul_pos hN hD).ne'
  refine ⟨be, s, jj, ⟨hreal u hu, hf⟩, fun x y => ?_, fun x hx => ?_, fun x y => ⟨m x y, rfl⟩, hc, fun s' hs' => ?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [hbe, hbe, ← hf, ← hf, ← trace_cc, cc_mul', cc_mul', cc_mul', cc_cc', cc_two, hreal u hu]
    congr 1; ring
  · have : (0 : ℝ) < ((f x x : ℚ) : ℝ) := by
      rw [← hf, trace_re]
      refine Finset.sum_pos (fun τ _ => ?_) Finset.univ_nonempty
      have h0 : τ (p x) ≠ 0 := (map_ne_zero τ).mpr (pairE_ne_zero ξ hξ h1 x hx)
      have e : (τ (2 * s * p x * cc (p x))).re = 2 * ((N * D) * (τ u).re) * Complex.normSq (τ (p x)) := by
        rw [mul_assoc, map_mul, map_mul τ (p x), emb_cc, Complex.mul_conj, hs]
        simp [map_ofNat]
      rw [e]
      have := hupos τ
      have := Complex.normSq_pos.mpr h0
      positivity
    rw [hbe]
    exact_mod_cast this
  · have hss : s' = s := by
      obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
        by_contra hx
        push Not at hx
        exact hξ (by ext y; simp [hx y])
      have h0 : p x ≠ 0 := pairE_ne_zero ξ hξ h1 x hx
      have h0' : cc (p x) ≠ 0 := fun h => h0 (by rw [← cc_cc' (p x), h]; simpa using cc_nat (E := E) 0)
      have : 2 * (s' - s) * p x * cc (p x) = 0 := by
        apply eq_zero_of_trace
        intro a
        have e1 := hs'.2 (a • x) x
        have e2 := hf (a • x) x
        rw [hbe, ← e2, ← sub_eq_zero, ← map_sub] at e1
        rw [← e1, hp, pairE_smul]
        congr 1; ring
      simpa [h0, h0', sub_eq_zero] using this
    subst hss
    refine ⟨hjj, fun ν a b c d => ?_⟩
    have := huniq _ (hfreq ν a b c) (by rw [mul_assoc ν, mul_assoc ν₀, d, hjj])
    exact mul_right_cancel₀ hND' this
end GlobalTheory.ArcQ.Isolate
