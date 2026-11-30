-- Prove2me | solution 1 for NUS.PackedCompressionState.iterate_round_results
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:31.408935+00:00
-- url     : https://prove2.me/submissions/f59214d4-bd2d-42b7-a182-88589bb3815a

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply


section
namespace NUS
open MinimalNUS
namespace CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
end CompressionState
namespace DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
end DepartingSystem
namespace ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
end ForestPivotPlan
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV
namespace PackedCompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
private theorem sqrt_le_five_six_of_shrink {a b : ℕ} (h : 3 * a ≤ 2 * b) :
    Real.sqrt a ≤ (5 / 6 : ℝ) * Real.sqrt b := by
  have ha0 : (0 : ℝ) ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hb0 : (0 : ℝ) ≤ Real.sqrt b := Real.sqrt_nonneg _
  have ha2 : (Real.sqrt a) ^ 2 = (a : ℝ) := Real.sq_sqrt (by positivity)
  have hb2 : (Real.sqrt b) ^ 2 = (b : ℝ) := Real.sq_sqrt (by positivity)
  have hr : (3 : ℝ) * a ≤ 2 * b := by exact_mod_cast h
  nlinarith
private theorem sqrt_le_two_thirds_of_two_shrinks {a b c : ℕ}
    (h₁ : 3 * b ≤ 2 * a) (h₂ : 3 * c ≤ 2 * b) :
    Real.sqrt c ≤ (2 / 3 : ℝ) * Real.sqrt a := by
  have ha0 : (0 : ℝ) ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hc0 : (0 : ℝ) ≤ Real.sqrt c := Real.sqrt_nonneg _
  have ha2 : (Real.sqrt a) ^ 2 = (a : ℝ) := Real.sq_sqrt (by positivity)
  have hc2 : (Real.sqrt c) ^ 2 = (c : ℝ) := Real.sq_sqrt (by positivity)
  have hr₁ : (3 : ℝ) * b ≤ 2 * a := by exact_mod_cast h₁
  have hr₂ : (3 : ℝ) * c ≤ 2 * b := by exact_mod_cast h₂
  nlinarith
end PackedCompressionState
end NUS
end

set_option autoImplicit false
open NUS
open MinimalNUS
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV
open NUS.PackedCompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
namespace NUS.PackedCompressionState
theorem _root_.solution (D₀ : ℝ) (hD₀ : 0 < D₀) (L mstar : ℕ)
    (hmstar16 : 16 ≤ mstar)
    (hstep : ∀ (X : PackedCompressionState S P) (M : ℤ),
      X.st.CoreBound M → 1 ≤ M →
      (∀ v, (X.st.blocks.block v).card < L) →
      mstar ≤ X.liveCard → Nonempty (RoundResult X M L D₀))
    (X : PackedCompressionState S P) (M : ℤ) (hM : X.st.CoreBound M)
    (hM1 : 1 ≤ M) (hlight : ∀ v, (X.st.blocks.block v).card < L) :
    Nonempty (IterationResult X M L mstar D₀) := by
  classical
  generalize hk : Nat.log 2 X.liveCard = k
  induction k using Nat.strong_induction_on generalizing X M with
  | h k ih =>
      subst k
      by_cases hterm : X.liveCard < mstar
      · refine ⟨
          { final := X
            rounds := 0
            sampleCost := 0
            heavyCost := 0
            terminal := hterm
            coreCard_eq := by simp
            sample_bound := by simp; positivity
            mass_charge := by simp
            coreBound := by simpa using hM
            light := hlight
            rounds_le := by omega }⟩
      · have hmstar : mstar ≤ X.liveCard := Nat.le_of_not_gt hterm
        let r₁ := Classical.choice (hstep X M hM hM1 hlight hmstar)
        by_cases hterm₁ : r₁.next.liveCard < mstar
        · refine ⟨
            { final := r₁.next
              rounds := 1
              sampleCost := r₁.sampleCost
              heavyCost := r₁.heavyCost
              terminal := hterm₁
              coreCard_eq := r₁.coreCard_eq
              sample_bound := by
                have hs := r₁.sample_bound
                have hsqrt : 0 ≤ Real.sqrt X.liveCard := Real.sqrt_nonneg _
                nlinarith
              mass_charge := r₁.mass_charge
              coreBound := by
                (convert r₁.coreBound using 1; norm_num)
              light := r₁.light
              rounds_le := by omega }⟩
        · have hmstar₁ : mstar ≤ r₁.next.liveCard := Nat.le_of_not_gt hterm₁
          have hM₁ : 1 ≤ 30 * M := by nlinarith
          let r₂ := Classical.choice
            (hstep r₁.next (30 * M) r₁.coreBound hM₁ r₁.light hmstar₁)
          by_cases hterm₂ : r₂.next.liveCard < mstar
          · refine ⟨
              { final := r₂.next
                rounds := 2
                sampleCost := r₁.sampleCost + r₂.sampleCost
                heavyCost := r₁.heavyCost + r₂.heavyCost
                terminal := hterm₂
                coreCard_eq := by
                  rw [r₂.coreCard_eq, r₁.coreCard_eq]
                  omega
                sample_bound := by
                  have hs₁ := r₁.sample_bound
                  have hs₂ := r₂.sample_bound
                  have hsqrt := sqrt_le_five_six_of_shrink r₁.live_shrink
                  have hsqrtD := mul_le_mul_of_nonneg_left hsqrt hD₀.le
                  have hroot : 0 ≤ Real.sqrt X.liveCard := Real.sqrt_nonneg _
                  norm_num [Nat.cast_add] at ⊢
                  nlinarith
                mass_charge := by
                  have h₁ := r₁.mass_charge
                  have h₂ := r₂.mass_charge
                  rw [Nat.mul_add]
                  omega
                coreBound := by
                  (convert r₂.coreBound using 1; norm_num; ring)
                light := r₂.light
                rounds_le := by omega }⟩
          · have hmstar₂ : mstar ≤ r₂.next.liveCard := Nat.le_of_not_gt hterm₂
            have hm₂pos : r₂.next.liveCard ≠ 0 := by omega
            have hhalf : 2 * r₂.next.liveCard ≤ X.liveCard := by
              have h₁ := r₁.live_shrink
              have h₂ := r₂.live_shrink
              omega
            have hpow : 2 ^ (Nat.log 2 r₂.next.liveCard + 1) ≤ X.liveCard := by
              rw [pow_succ]
              have hp := Nat.pow_log_le_self 2 hm₂pos
              omega
            have hlog : Nat.log 2 r₂.next.liveCard < Nat.log 2 X.liveCard := by
              have hl := Nat.le_log_of_pow_le (by norm_num) hpow
              omega
            let fut := Classical.choice
              (ih (Nat.log 2 r₂.next.liveCard) hlog r₂.next (30 * (30 * M))
                r₂.coreBound (by nlinarith) r₂.light rfl)
            refine ⟨
              { final := fut.final
                rounds := fut.rounds + 2
                sampleCost := r₁.sampleCost + r₂.sampleCost + fut.sampleCost
                heavyCost := r₁.heavyCost + r₂.heavyCost + fut.heavyCost
                terminal := fut.terminal
                coreCard_eq := by
                  rw [fut.coreCard_eq, r₂.coreCard_eq, r₁.coreCard_eq]
                  omega
                sample_bound := by
                  have hs₁ := r₁.sample_bound
                  have hs₂ := r₂.sample_bound
                  have hsf := fut.sample_bound
                  have hsqrt₁ := sqrt_le_five_six_of_shrink r₁.live_shrink
                  have hsqrt₂ := sqrt_le_two_thirds_of_two_shrinks
                    r₁.live_shrink r₂.live_shrink
                  have hsqrtD₁ := mul_le_mul_of_nonneg_left hsqrt₁ hD₀.le
                  have hsqrtD₂ := mul_le_mul_of_nonneg_left hsqrt₂ hD₀.le
                  have hroot : 0 ≤ Real.sqrt X.liveCard := Real.sqrt_nonneg _
                  norm_cast at hs₁ hs₂ hsf
                  norm_num [Nat.cast_add] at ⊢
                  nlinarith
                mass_charge := by
                  have h₁ := r₁.mass_charge
                  have h₂ := r₂.mass_charge
                  have hf := fut.mass_charge
                  rw [Nat.mul_add, Nat.mul_add]
                  omega
                coreBound := by
                  have hc := fut.coreBound
                  convert hc using 1
                  rw [pow_add]
                  ring
                light := fut.light
                rounds_le := by
                  have hr := fut.rounds_le
                  omega }⟩
end NUS.PackedCompressionState
