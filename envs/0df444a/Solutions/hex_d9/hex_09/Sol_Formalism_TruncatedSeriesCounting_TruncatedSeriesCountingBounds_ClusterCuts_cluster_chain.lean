-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.cluster_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:37:17.717186+00:00
-- url     : https://prove2.me/submissions/1ec19f1d-fa19-4d00-aa6b-1e80bae91275

import Definitions.hex_7f.hex_b2.Def_Formalism_TruncatedSeriesCounting_PowMemSpanOfMemSpanLinearDistinguished
import Definitions.hex_33.hex_e3.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CutsExist
import Theorems.hex_43.hex_e7.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_chain_trans
import Theorems.hex_3a.hex_e2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_fill
import Theorems.hex_86.hex_bc.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds
open Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
variable (j : ℕ) (th : ℤ → Prop) [DecidablePred th]
variable {j th}
namespace Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
theorem _root_.solution (hC : ClustersZ j th) (hj : 1 ≤ j) (B : ℤ) (hB : th B)
    (hBl : ∀ i : ℤ, B < i → i ≤ B + j → ¬ th i) :
    ∀ (N : ℕ) (a : ℤ), B - a ≤ N → a < B → (∀ i : ℤ, a < i → i ≤ a + j → ¬ th i) →
      Chain j th a B := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a hN haB hfree
    have hex : ∃ k : ℕ, th (a + 1 + k) :=
      ⟨(B - a - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; convert hB using 1; ring⟩
    set k0 := Nat.find hex with hk0
    have hfth : th (a + 1 + k0) := Nat.find_spec hex
    have hkB : k0 ≤ (B - a - 1).toNat :=
      Nat.find_min' hex (by rw [Int.toNat_of_nonneg (by omega)]; convert hB using 1; ring)
    have hkB' : a + 1 + (k0 : ℤ) ≤ B := by
      have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ B - a - 1 by omega)
      omega
    have hmin : ∀ i : ℤ, a < i → i < a + 1 + k0 → ¬ th i := by
      intro i hi1 hi2 hi
      obtain ⟨k', hk'⟩ : ∃ k' : ℕ, (k' : ℤ) = i - a - 1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
      have hlt : k' < k0 := by omega
      exact Nat.find_min hex hlt (by rw [show a + 1 + (k' : ℤ) = i by omega]; exact hi)
    set f : ℤ := a + 1 + k0 with hfdef
    have hfa : a + j < f := by
      by_contra hc
      push Not at hc
      exact hfree f (by omega) hc hfth
    obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = f - 1 - a := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have hsfree : ∀ i : ℤ, a < i → i ≤ a + s → ¬ th i := fun i h1 h2 => hmin i h1 (by omega)

    have cont : ∀ e : ℤ, a < e → e ≤ B → (∀ i : ℤ, e < i → i ≤ e + j → ¬ th i) →
        Chain j th a e → Chain j th a B := by
      intro e hae heB hel hc
      rcases eq_or_lt_of_le heB with h | h
      · rw [← h]; exact hc
      · obtain ⟨N', hN'⟩ : ∃ N' : ℕ, (N' : ℤ) = B - e := ⟨_, Int.toNat_of_nonneg (by omega)⟩
        exact chain_trans hc (ih N' (by omega) e (by omega) h hel)
    by_cases hl : ∀ i : ℤ, f < i → i ≤ f + j → ¬ th i
    · apply cont f (by omega) hkB' hl
      apply fill hj s a f (by omega) hsfree (by omega) (by omega)
      calc ((Finset.Ioc (a + s) f).filter th).card ≤ (Finset.Ioc (a + s) f).card :=
            Finset.card_filter_le _ _
        _ = 1 := by rw [Int.card_Ioc, show f - (a + s) = 1 by omega]; rfl
        _ ≤ 2 := by norm_num
    · push Not at hl
      obtain ⟨g, hfg, hgf, hg⟩ := hl
      obtain ⟨hmid, hgl⟩ := pair hC hfth hg hfg hgf
      have hgB : g ≤ B := by
        by_contra hc
        push Not at hc
        rcases eq_or_lt_of_le hkB' with h | h
        · exact hBl g (by omega) (by omega) hg
        · exact hmid B h hc hB
      apply cont g (by omega) hgB hgl
      apply fill hj s a g (by omega) hsfree (by omega) (by omega)
      calc ((Finset.Ioc (a + s) g).filter th).card ≤ ({f, g} : Finset ℤ).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hc
            push Not at hc
            exact hmid i (by omega) (lt_of_le_of_ne hi.1.2 hc.2) hi.2
        _ ≤ 2 := Finset.card_le_two
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
