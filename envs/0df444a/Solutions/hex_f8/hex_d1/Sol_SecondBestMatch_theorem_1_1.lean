-- Prove2me | solution 1 for SecondBestMatch.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:29:32.425234+00:00
-- url     : https://prove2.me/submissions/32adbf99-2f11-411d-b84e-c6b55daa2602

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_be.hex_09.Def_SecondBestMatch_IsSBFeasible
import Definitions.hex_f9.hex_d2.Def_SecondBestMatch_ordGFT
import Definitions.hex_34.hex_48.Def_SecondBestMatch_firstBestGFT
import Definitions.hex_7c.hex_ed.Def_SecondBestMatch_secondBest
import Theorems.hex_c0.hex_0b.Thm_SecondBestMatch_theorem_4_10
import Theorems.hex_fb.hex_36.Thm_SecondBestMatch_lemma_C_1
import Theorems.hex_2d.hex_91.Thm_SecondBestMatch_lemma_C_2
import Theorems.hex_cf.hex_a9.Thm_SecondBestMatch_sb_wellposed
import Theorems.hex_35.hex_c4.Thm_SecondBestMatch_roundedMarket_finiteSupport
import Theorems.hex_43.hex_5e.Thm_SecondBestMatch_lagrangian_tight_half
import Theorems.hex_28.hex_44.Thm_SecondBestMatch_feasible_virtGFT_nonneg

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.Top

theorem sb_ge_of_feasible {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (A : Mechanism B S) (hA : IsSBFeasible m A) :
    ordGFT m A.alloc ≤ secondBest m := by
  apply le_csSup
  · refine ⟨(m.edges.card : ℝ), ?_⟩
    rintro g ⟨A', hA', rfl⟩
    exact (sb_wellposed m hm).2 A' hA'
  · exact ⟨A, hA, rfl⟩

theorem sb_rounded_le {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) (hn : 1 ≤ n) :
    secondBest (roundedMarket m n) ≤ secondBest m := by
  have hmn := (roundedMarket_finiteSupport m hm n).1
  apply csSup_le
  · obtain ⟨A, hA, -⟩ := (sb_wellposed _ hmn).1
    exact ⟨_, A, hA, rfl⟩
  · rintro g ⟨A, hA, rfl⟩
    obtain ⟨A', hA', hle⟩ := lemma_C_2 m hm n hn A hA
    exact hle.trans (sb_ge_of_feasible m hm A' hA')

end SecondBestMatch.Top

open SecondBestMatch SecondBestMatch.Top in
theorem solution :
    (∀ {B S : Type} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] (m : Market B S),
      IsUnitMarket m → 1 / 2 * firstBestGFT m ≤ secondBest m) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (n k : ℕ) (m : Market (Fin n) (Fin k)),
      IsUnitMarket m ∧ 0 < firstBestGFT m ∧
        ∀ A : Mechanism (Fin n) (Fin k), IsSBFeasible m A →
          ordGFT m A.alloc ≤ (1 / 2 + ε) * firstBestGFT m) := by
  refine ⟨?_, ?_⟩
  · intro B S _ _ _ _ m hm
    have key : ∀ n : ℕ, 1 ≤ n →
        1 / 2 * firstBestGFT (roundedMarket m n) ≤ secondBest m := by
      intro n hn
      have hfs := roundedMarket_finiteSupport m hm n
      exact (theorem_4_10 (roundedMarket m n) hfs.1 hfs.2).trans (sb_rounded_le m hm n hn)
    have hlim : Tendsto (fun n : ℕ => 1 / 2 * firstBestGFT (roundedMarket m n)) atTop
        (𝓝 (1 / 2 * firstBestGFT m)) := ((lemma_C_1 m hm).2).const_mul _
    exact le_of_tendsto hlim (eventually_atTop.2 ⟨1, key⟩)
  · intro ε hε
    obtain ⟨α, m, hα, -, -, hm, hfs, hFB, hL⟩ := lagrangian_tight_half ε hε
    refine ⟨1, 1, m, hm, hFB, fun A hA => ?_⟩
    obtain ⟨hP, hB⟩ := feasible_virtGFT_nonneg m hm hfs A hA
    have h1 := hL A.alloc hP
    have h2 : 0 ≤ α * virtGFT m A.alloc := mul_nonneg hα hB
    linarith
