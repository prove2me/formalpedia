-- Prove2me | solution 1 for UpperTheory.Win.badShare_win
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:32:05.413725+00:00
-- url     : https://prove2.me/submissions/0abc71ce-9ac7-46bd-a384-64a479887924

import Mathlib
import Definitions.hex_7c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDivSqrtLeFourExp
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadRowsShareBoundTwoPrimesStatement
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_23.hex_77.Thm_GlobalTheory_BadShare_badBound_numbers
import Theorems.hex_da.hex_78.Thm_GlobalTheory_T_badRows_share_bound_two_primes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare Formalism.BasicNotions Formalism.MainNotions
open UpperTheory UpperTheory.Win
namespace UpperTheory.Win
theorem _root_.solution (eps C : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ z : ℝ, z ≤ eps →
    ∀ (g₁ g₂ : ℕ) [Fact g₁.Prime] [Fact g₂.Prime] (N m q d f : ℕ) (ι₁ ι₂ : Type) [Fintype ι₁] [Fintype ι₂],
    Fintype.card ι₁ = f → Fintype.card ι₂ = f → PrimeOK g₁ q d → PrimeOK g₂ q d →
    Real.exp (8 * x ^ eps) ≤ g₁ → Real.exp (8 * x ^ eps) ≤ g₂ → x ^ (2 : ℝ) ≤ f → (f : ℝ) ≤ x ^ C → (m : ℝ) ≤ x ^ C →
    x ^ eps ≤ N → (N : ℝ) ≤ x ^ C → 2 * ((f : ℝ) * m) / ((min q d : ℕ) : ℝ) ≤ Real.exp (-(x ^ (z / 7))) →
    ∀ (L₁ : ι₁ → Lev g₁ N) (L₂ : ι₂ → Lev g₂ N) (τ₁ : ι₁ → (ZMod g₁)[X] → GG g₁ N → ℂ) (τ₂ : ι₂ → (ZMod g₂)[X] → GG g₂ N → ℂ),
    (∀ v, IsSeries (τ₁ v)) → (∀ v, IsSeries (τ₂ v)) →
    ∀ (ch₁ : ι₁ → Fin m → (ZMod g₁)ˣ) (ch₂ : ι₂ → Fin m → (ZMod g₂)ˣ)
      (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (ρ : Representation ℂ ((ι₁ → GG g₁ N) × (ι₂ → GG g₂ N)) M), CountAt ρ 0 →
    ∃ del : ℝ, 0 ≤ del ∧ del ≤ Real.exp (-(x ^ (z / 7))) ∧
      (1 - del) * (rk ρ (tens2 (tens fun v => (L₁ v).e) (tens fun v => (L₂ v).e)) : ℝ) ≤
        (rk ρ (conv (tens2 (eGood τ₁ ch₁) (eGood τ₂ ch₂)) (tens2 (tens fun v => (L₁ v).e) (tens fun v => (L₂ v).e))) : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := badBound_numbers eps C heps heps1
  refine ⟨max x₀ 1, ?_⟩
  intro x hx z hz g₁ g₂ _ _ N m q d f ι₁ ι₂ _ _ h1 h2 hp1 hp2 hg1 hg2 hf hf' hm hN hN' hq
    L₁ L₂ τ₁ τ₂ ht1 ht2 ch₁ ch₂ M _ _ _ ρ hC
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hf0 : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
  have hE : Real.exp (-(x ^ (eps / 7))) ≤ Real.exp (-(x ^ (z / 7))) :=
    Real.exp_le_exp.2 (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
  have hE0 := Real.exp_pos (-(x ^ (z / 7)))
  have one : ∀ g : ℝ, Real.exp (8 * x ^ eps) ≤ g →
      max 0 (badBound g f m N ((min q d : ℕ) : ℝ)) ≤ Real.exp (-(x ^ (z / 7))) / 2 := by
    intro g hg
    obtain ⟨-, -, hb⟩ := hx₀ x ((le_max_left _ _).trans hx) g f m N _ hg hf hf' hm0 hm hN hN' le_rfl
    refine max_le (by linarith) ?_
    have e : badBound g f m N ((min q d : ℕ) : ℝ) = badBound g f m N (Real.exp (x ^ (eps / 6))) +
        2 * ((f : ℝ) * m) / ((min q d : ℕ) : ℝ) / 4 - 2 * f * m * (1 / (4 * Real.exp (x ^ (eps / 6)))) := by
      unfold badBound; ring
    have : 0 ≤ 2 * (f : ℝ) * m * (1 / (4 * Real.exp (x ^ (eps / 6)))) := by positivity
    rw [e]; linarith
  obtain ⟨hN5, -, -⟩ := hx₀ x ((le_max_left _ _).trans hx) g₁ f m N _ hg1 hf hf' hm0 hm hN hN' le_rfl
  have hN5' : 100000 ≤ N := by exact_mod_cast hN5
  have key := GlobalTheory.T.badRows_share_bound_two_primes g₁ g₂ N m q d ι₁ ι₂ hN5' hp1 hp2 L₁ L₂ τ₁ τ₂ ht1 ht2 ch₁ ch₂ M ρ 0 le_rfl (by norm_num) hC
  rw [h1, h2] at key
  refine ⟨_, ?_, ?_, key⟩
  · have := le_max_left 0 (badBound g₁ f m N ((min q d : ℕ) : ℝ))
    have := le_max_left 0 (badBound g₂ f m N ((min q d : ℕ) : ℝ))
    norm_num only
    linarith
  · have := one g₁ hg1
    have := one g₂ hg2
    norm_num only
    linarith
end UpperTheory.Win
