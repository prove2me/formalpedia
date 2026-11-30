-- Prove2me | solution 1 for Hadamard.OrderOne.sum_multiplicity_zeros_le_of_order_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:41:58.581032+00:00
-- url     : https://prove2.me/submissions/ff062511-ee26-4745-89a2-218601418ee7

import Mathlib.Data.Set.Card
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Theorems.hex_90.hex_a8.Thm_Hadamard_OrderOne_mem_divisor_support_of_zero
import Theorems.hex_f9.hex_d2.Thm_Hadamard_ZeroCounting_maxModulus_le_exp_rpow_of_order_le
import Theorems.hex_b8.hex_ea.Thm_Hadamard_ZeroCounting_sum_zeros_multiplicity_le_of_max_one_maxModulus
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Complex Real Filter Metric MeromorphicOn
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) {lam : ℝ} (hf_order_le : order f ≤ lam)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, ∀ r : ℝ, R₀ ≤ r →
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0) ≤
          ((2 * r) ^ (lam + ε) - Real.log ‖f 0‖) / Real.log 2 := by
  classical
  intro ε hε
  have hf0 : f 0 ≠ 0 := by
    intro hf0
    rcases (h_zeros_only 0).1 hf0 with ⟨ρ, hρ⟩
    exact (h_z_ne_zero ρ) (by simp [hρ])
  obtain ⟨R₁, hmax⟩ :=
    Hadamard.ZeroCounting.maxModulus_le_exp_rpow_of_order_le f hf_finite hf_order_le ε hε
  refine ⟨max R₁ 1, ?_⟩
  intro r hr
  have hr_ge_R1 : R₁ ≤ 2 * r := by
    have hR1_le : R₁ ≤ r := le_trans (le_max_left _ _) hr
    have hr_pos : 0 < r :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (le_max_right R₁ 1) hr)
    calc
      R₁ ≤ r := hR1_le
      _ ≤ 2 * r := by nlinarith
  have hRpos : 0 < 2 * r := by
    have : (0 : ℝ) < r := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right R₁ 1) hr)
    linarith
  -- Jensen bound on the sum of divisor weights in `‖u‖ ≤ r` for the divisor on `‖u‖ ≤ 2r`.
  have hdiv_bound :
      (∑ᶠ u : ℂ,
          if ‖u‖ ≤ r then
            ((MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 * r)|) u : ℤ) : ℝ)
          else 0)
        ≤ (Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖) / Real.log 2 := by
    simpa using
      Hadamard.ZeroCounting.sum_zeros_multiplicity_le_of_max_one_maxModulus (f := f)
        (R := (2 * r)) (by exact hRpos) hf_entire hf0
  -- Compare the multiplicity sum over `Z.Zero` to the divisor-weight sum over `ℂ`.
  have hbound1 :
      (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0)
        ≤ (Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖) / Real.log 2 := by
    -- Same proof as in the `order ≤ 1` version; only the max-modulus bound changes.
    let U : Set ℂ := closedBall (0 : ℂ) |(2 * r)|
    let D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
    have hmer : MeromorphicOn f U := fun z _ => (hf_entire.analyticAt z).meromorphicAt
    have hD_fin : (D.support : Set ℂ).Finite :=
      D.finiteSupport (isCompact_closedBall (0 : ℂ) |(2 * r)|)
    have hD_nonneg : 0 ≤ D := by
      have hf_an : AnalyticOnNhd ℂ f U := by
        intro z _
        exact hf_entire.analyticAt z
      exact hf_an.divisor_nonneg
    let Sρ : Set Z.Zero := {ρ : Z.Zero | ‖Z.z ρ‖ ≤ r}
    have hImage : Z.z '' Sρ ⊆ D.support := by
      intro u hu
      rcases hu with ⟨ρ, hρ, rfl⟩
      have hu_mem : Z.z ρ ∈ U := by
        have : ‖Z.z ρ‖ ≤ 2 * r :=
          le_trans (by simpa [Sρ, Set.mem_ofPred_eq] using hρ) (by linarith)
        simpa [U, Metric.mem_closedBall, dist_eq_norm, abs_of_pos hRpos] using this
      have : Z.z ρ ∈ (MeromorphicOn.divisor f U).support :=
        mem_divisor_support_of_zero
          (f := f) hf_entire (R := (2 * r)) (u := Z.z ρ) hu_mem hf0 (Z.isZero ρ)
      simpa [D, U] using this
    have hImageFinite : (Z.z '' Sρ).Finite := hD_fin.subset hImage
    have hSρ_fin : Sρ.Finite := Set.Finite.of_finite_image hImageFinite (h_inj.injOn)
    let sZ : Finset Z.Zero := hSρ_fin.toFinset
    let sU : Finset ℂ := sZ.image Z.z
    have hLHS :
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0)
          = ∑ ρ ∈ sZ, (analyticOrderNatAt f (Z.z ρ) : ℝ) := by
      have hsupp :
          Function.support (fun ρ : Z.Zero =>
              if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0) ⊆ sZ := by
        intro ρ hρ
        have hne :
            (if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0) ≠ 0 :=
          Function.mem_support.1 hρ
        have hle : ‖Z.z ρ‖ ≤ r := by
          by_contra hle
          apply hne
          simp [hle]
        have : ρ ∈ Sρ := by
          simpa [Sρ, Set.mem_ofPred_eq] using hle
        exact hSρ_fin.mem_toFinset.2 this
      have :=
        (finsum_eq_sum_of_support_subset
          (f := fun ρ : Z.Zero =>
            if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0)
          (s := sZ) hsupp)
      have hsum_if :
          (∑ ρ ∈ sZ, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0) =
            ∑ ρ ∈ sZ, (analyticOrderNatAt f (Z.z ρ) : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro ρ hρ
        have hρS : ρ ∈ Sρ := hSρ_fin.mem_toFinset.1 hρ
        have hle : ‖Z.z ρ‖ ≤ r := by simpa [Sρ, Set.mem_ofPred_eq] using hρS
        simp [hle]
      simpa [hsum_if] using this
    have hsum_image :
        (∑ ρ ∈ sZ, (analyticOrderNatAt f (Z.z ρ) : ℝ))
          = ∑ u ∈ sU, (analyticOrderNatAt f u : ℝ) := by
      have hinjOn : Set.InjOn Z.z (sZ : Set Z.Zero) := h_inj.injOn
      simpa [sU] using (Finset.sum_image (f := fun u : ℂ => (analyticOrderNatAt f u : ℝ))
        (s := sZ) (g := Z.z) hinjOn).symm
    have hsum_divisor :
        (∑ u ∈ sU, (analyticOrderNatAt f u : ℝ))
          = ∑ u ∈ sU, (D u : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      have huU : u ∈ U := by
        rcases Finset.mem_image.1 hu with ⟨ρ, hρ, rfl⟩
        have hρS : ρ ∈ Sρ := hSρ_fin.mem_toFinset.1 hρ
        have hle : ‖Z.z ρ‖ ≤ r := by simpa [Sρ, Set.mem_ofPred_eq] using hρS
        have : ‖Z.z ρ‖ ≤ 2 * r := le_trans hle (by linarith)
        simpa [U, Metric.mem_closedBall, dist_eq_norm, abs_of_pos hRpos] using this
      have hf_anU : AnalyticOnNhd ℂ f U := by
        intro z _
        exact hf_entire.analyticAt z
      have h0U : (0 : ℂ) ∈ U := by
        simp [U, Metric.mem_closedBall]
      have hpreU : IsPreconnected U := (convex_closedBall (0 : ℂ) |(2 * r)|).isPreconnected
      have horder0 : analyticOrderAt f 0 = 0 :=
        (hf_entire.analyticAt 0).analyticOrderAt_eq_zero.2 hf0
      have horder0_ne_top : analyticOrderAt f 0 ≠ ⊤ := by simp [horder0]
      have horder_ne_top : analyticOrderAt f u ≠ ⊤ :=
        hf_anU.analyticOrderAt_ne_top_of_isPreconnected hpreU h0U huU horder0_ne_top
      have hDu :
          MeromorphicOn.divisor f U u = (analyticOrderNatAt f u : ℤ) := by
        have han_u : AnalyticAt ℂ f u := hf_entire.analyticAt u
        have hdiv_apply :
            MeromorphicOn.divisor f U u = (meromorphicOrderAt f u).untop₀ :=
          MeromorphicOn.divisor_apply hmer huU
        have hmerOrder_u : meromorphicOrderAt f u = (analyticOrderAt f u).map (↑) :=
          han_u.meromorphicOrderAt_eq
        obtain ⟨n, hn : (n : ℕ∞) = analyticOrderAt f u⟩ := ENat.ne_top_iff_exists.mp horder_ne_top
        have hnNat : analyticOrderNatAt f u = n := by
          simp [analyticOrderNatAt, hn.symm]
        have : MeromorphicOn.divisor f U u = (n : ℤ) := by
          rw [hdiv_apply, hmerOrder_u, hn.symm]
          simp
        rw [hnNat]
        exact this
      have : (analyticOrderNatAt f u : ℝ) = (D u : ℝ) := by
        have hDu' : D u = (analyticOrderNatAt f u : ℤ) := by simpa [D] using hDu
        exact_mod_cast hDu'.symm
      exact this
    let Su : Set ℂ := {u : ℂ | u ∈ D.support ∧ ‖u‖ ≤ r}
    have hSu_fin : Su.Finite := by
      refine hD_fin.subset ?_
      intro u hu
      exact hu.1
    let sSu : Finset ℂ := hSu_fin.toFinset
    have hsU_sub : sU ⊆ sSu := by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨ρ, hρ, rfl⟩
      have hρS : ρ ∈ Sρ := hSρ_fin.mem_toFinset.1 hρ
      have hle : ‖Z.z ρ‖ ≤ r := by simpa [Sρ, Set.mem_ofPred_eq] using hρS
      have hz_support : Z.z ρ ∈ D.support := by
        have hz_mem : Z.z ρ ∈ U := by
          have : ‖Z.z ρ‖ ≤ 2 * r := le_trans hle (by linarith)
          simpa [U, Metric.mem_closedBall, dist_eq_norm, abs_of_pos hRpos] using this
        have : Z.z ρ ∈ (MeromorphicOn.divisor f U).support :=
          mem_divisor_support_of_zero
            (f := f) hf_entire (R := (2 * r)) (u := Z.z ρ) hz_mem hf0 (Z.isZero ρ)
        simpa [D, U] using this
      have : (Z.z ρ) ∈ Su := ⟨hz_support, hle⟩
      exact hSu_fin.mem_toFinset.2 this
    have hSu_nonneg : ∀ u ∈ sSu, u ∉ sU → 0 ≤ (D u : ℝ) := by
      intro u hu _
      have hDu0 : (0 : ℤ) ≤ D u := hD_nonneg u
      exact_mod_cast hDu0
    have hsum_le :
        (∑ u ∈ sU, (D u : ℝ)) ≤ ∑ u ∈ sSu, (D u : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsU_sub hSu_nonneg
    have hsumSu_eq :
        (∑ᶠ u : ℂ, if ‖u‖ ≤ r then ((D u : ℤ) : ℝ) else 0) = ∑ u ∈ sSu, (D u : ℝ) := by
      have hsupp :
          Function.support (fun u : ℂ => if ‖u‖ ≤ r then ((D u : ℤ) : ℝ) else 0) ⊆ sSu := by
        intro u hu
        have hne : (if ‖u‖ ≤ r then ((D u : ℤ) : ℝ) else 0) ≠ 0 :=
          Function.mem_support.1 hu
        have hle : ‖u‖ ≤ r := by
          by_contra hle
          apply hne
          simp [hle]
        have hDu : D u ≠ 0 := by
          intro hDu0
          apply hne
          simp [hle, hDu0]
        have huS : u ∈ Su := by
          refine ⟨?_, hle⟩
          have : u ∈ Function.support (fun x : ℂ => D x) := Function.mem_support.2 hDu
          simpa [Function.locallyFinsuppWithin.support] using this
        exact hSu_fin.mem_toFinset.2 huS
      have :=
        (finsum_eq_sum_of_support_subset
          (f := fun u : ℂ => if ‖u‖ ≤ r then ((D u : ℤ) : ℝ) else 0)
          (s := sSu) hsupp)
      have hsum_if :
          (∑ u ∈ sSu, if ‖u‖ ≤ r then ((D u : ℤ) : ℝ) else 0) = ∑ u ∈ sSu, (D u : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro u hu
        have huS : u ∈ Su := hSu_fin.mem_toFinset.1 hu
        have hle : ‖u‖ ≤ r := huS.2
        simp [hle]
      simpa [hsum_if] using this
    have hcompare :
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0)
          ≤ (∑ᶠ u : ℂ, if ‖u‖ ≤ r then ((MeromorphicOn.divisor f U u : ℤ) : ℝ) else 0) := by
      calc
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0)
            = ∑ ρ ∈ sZ, (analyticOrderNatAt f (Z.z ρ) : ℝ) := hLHS
        _ = ∑ u ∈ sU, (analyticOrderNatAt f u : ℝ) := by simp [hsum_image]
        _ = ∑ u ∈ sU, (D u : ℝ) := hsum_divisor
        _ ≤ ∑ u ∈ sSu, (D u : ℝ) := hsum_le
        _ = (∑ᶠ u : ℂ, if ‖u‖ ≤ r then ((D u : ℤ) : ℝ) else 0) := by simp [hsumSu_eq]
        _ = (∑ᶠ u : ℂ, if ‖u‖ ≤ r then ((MeromorphicOn.divisor f U u : ℤ) : ℝ) else 0) := by rfl
    have hdiv_bound' :
        (∑ᶠ u : ℂ, if ‖u‖ ≤ r then ((MeromorphicOn.divisor f U u : ℤ) : ℝ) else 0) ≤
          (Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖) / Real.log 2 := by
      simpa [U] using hdiv_bound
    exact le_trans hcompare hdiv_bound'
  -- Replace `log (max 1 (maxModulus f (2r)))` using the max-modulus growth bound (general order).
  have hM_le : maxModulus f (2 * r) ≤ Real.exp ((2 * r) ^ (lam + ε)) :=
    hmax (2 * r) hr_ge_R1
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((2 * r) ^ (lam + ε)) := by
    have : 0 ≤ (2 * r) ^ (lam + ε) := Real.rpow_nonneg (le_of_lt hRpos) _
    simpa using Real.one_le_exp this
  have hmax1_le : max 1 (maxModulus f (2 * r)) ≤ Real.exp ((2 * r) ^ (lam + ε)) :=
    max_le hexp_ge1 hM_le
  have hlog_le : Real.log (max 1 (maxModulus f (2 * r))) ≤ (2 * r) ^ (lam + ε) := by
    have hpos : 0 < max 1 (maxModulus f (2 * r)) := by
      have : (0 : ℝ) < (1 : ℝ) := by norm_num
      exact lt_of_lt_of_le this (le_max_left _ _)
    have := Real.log_le_log hpos hmax1_le
    simpa [Real.log_exp] using this
  have hnum :
      Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖
        ≤ (2 * r) ^ (lam + ε) - Real.log ‖f 0‖ :=
    sub_le_sub_right hlog_le _
  have hden : 0 ≤ Real.log 2 := by
    exact le_of_lt (by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hfrac :
      (Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖) / Real.log 2
        ≤ ((2 * r) ^ (lam + ε) - Real.log ‖f 0‖) / Real.log 2 :=
    div_le_div_of_nonneg_right hnum hden
  exact le_trans hbound1 hfrac
end Hadamard.OrderOne
