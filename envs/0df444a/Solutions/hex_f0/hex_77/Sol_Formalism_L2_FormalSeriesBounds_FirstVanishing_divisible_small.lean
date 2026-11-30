-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstVanishing.divisible_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:12:57.791184+00:00
-- url     : https://prove2.me/submissions/f1daf163-1af0-42a0-b4e0-430ebc48341d

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.FirstVanishing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.FirstVanishing
theorem _root_.solution {σ : Type} {l : ℕ} (μ : σ →₀ ℕ) (hdiv : ∀ s, l ∣ μ s)
    (hdeg : μ.degree < 2 * l) : μ = 0 ∨ ∃ s, μ = Finsupp.single s l := by
  classical
  by_cases h0 : μ = 0
  · exact Or.inl h0
  right
  have hsum : μ.degree = ∑ t ∈ μ.support, μ t := rfl
  obtain ⟨s, hs⟩ : ∃ s, μ s ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact h0 (Finsupp.ext hall)
  have hmem : s ∈ μ.support := Finsupp.mem_support_iff.mpr hs
  have htot := Finset.add_sum_erase μ.support (fun t => μ t) hmem
  rw [← hsum] at htot
  obtain ⟨k, hk⟩ := hdiv s
  have hk1 : k ≠ 0 := by
    rintro rfl
    simp at hk
    exact hs hk
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      simp at hk
      exact absurd hk hs
    · exact h
  have hk2 : k = 1 := by
    by_contra hk2
    have : 2 * l ≤ μ s := by
      rw [hk]
      have : 2 ≤ k := by omega
      nlinarith
    omega
  subst hk2
  rw [mul_one] at hk
  have hrest0 : ∑ t ∈ μ.support.erase s, μ t < l := by omega
  have hrest : ∀ t, t ≠ s → μ t = 0 := by
    intro t ht
    by_contra hne
    have htm : t ∈ μ.support.erase s := Finset.mem_erase.mpr ⟨ht, Finsupp.mem_support_iff.mpr hne⟩
    have hle : μ t ≤ ∑ t ∈ μ.support.erase s, μ t :=
      Finset.single_le_sum (f := fun t => μ t) (fun _ _ => Nat.zero_le _) htm
    obtain ⟨m, hm⟩ := hdiv t
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
      exact hne hm
    have : l ≤ μ t := by
      rw [hm]
      exact Nat.le_mul_of_pos_right l (Nat.pos_of_ne_zero hm0)
    omega
  refine ⟨s, ?_⟩
  ext t
  by_cases ht : t = s
  · subst ht
    simp [hk]
  · rw [Finsupp.single_apply, if_neg (Ne.symm ht), hrest t ht]
end Formalism.L2.FormalSeriesBounds.FirstVanishing
