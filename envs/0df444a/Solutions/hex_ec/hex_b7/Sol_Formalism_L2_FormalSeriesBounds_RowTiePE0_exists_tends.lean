-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.exists_tends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:21:23.296153+00:00
-- url     : https://prove2.me/submissions/72d2f0c4-b755-467b-9efa-5da4384b16cc

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePE0
section Seq
variable {C : Type} [Field C] {V : VF C}
private theorem ge_tele_lemma_7 {s : ℕ → C} {w : ℝ} {a : ℕ} (h : ∀ m ≥ a, V.Ge w (s (m + 1) - s m)) :
    ∀ b ≥ a, V.Ge w (s b - s a) := by
  intro b (hb : a ≤ b)
  induction b, hb using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact ge_zero_lemma w
  | succ b hab ih =>
    have e : s (b + 1) - s a = (s (b + 1) - s b) + (s b - s a) := by ring
    rw [e]
    exact ge_add_lemma_2 (h b hab) ih
end Seq
section Ser
variable {C : Type} [Field C] {V : VF C} {σ : Type}
end Ser
end RowTiePE0
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
theorem _root_.solution
    (hc : ∀ s : ℕ → C, (∀ n : ℕ, V.Ge n (s (n + 1) - s n)) → ∃ x, ∀ n : ℕ, V.Ge n (x - s n))
    {s : ℕ → C} (hs : ∀ N : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, V.Ge N (s (n + 1) - s n)) : ∃ x, Tends V s x := by
  choose φ hφ using hs
  obtain ⟨ψ, hψφ, hψle⟩ : ∃ ψ : ℕ → ℕ, (∀ N, φ N ≤ ψ N) ∧ (∀ N M, N ≤ M → ψ N ≤ ψ M) :=
    ⟨fun N => ∑ k ∈ Finset.range (N + 1), φ k,
      fun N => Finset.single_le_sum (f := φ) (fun k _ => Nat.zero_le (φ k))
        (Finset.mem_range.mpr (Nat.lt_succ_self N)),
      fun N M h => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))⟩
  have tail : ∀ N : ℕ, ∀ n ≥ ψ N, V.Ge (N : ℝ) (s n - s (ψ N)) := fun N =>
    ge_tele_lemma_7 (fun m hm => hφ N m (le_trans (hψφ N) hm))
  obtain ⟨x, hx⟩ := hc (fun N => s (ψ N))
    (fun N => tail N (ψ (N + 1)) (hψle N (N + 1) (Nat.le_succ N)))
  refine ⟨x, ?_⟩
  intro w
  refine ⟨ψ ⌈w⌉₊, fun n hn => ?_⟩
  have A : V.Ge ((⌈w⌉₊ : ℕ) : ℝ) (x - s (ψ ⌈w⌉₊)) := hx ⌈w⌉₊
  have B := tail ⌈w⌉₊ n hn
  have e : x - s n = (x - s (ψ ⌈w⌉₊)) - (s n - s (ψ ⌈w⌉₊)) := by ring
  rw [e]
  exact ge_mono_lemma_5 (Nat.le_ceil w) (ge_sub_lemma_4 A B)
end Formalism.L2.FormalSeriesBounds.RowTiePE0
