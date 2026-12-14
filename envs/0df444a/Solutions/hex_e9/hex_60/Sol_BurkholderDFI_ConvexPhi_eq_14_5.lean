-- Prove2me | solution 1 for BurkholderDFI.ConvexPhi.eq_14_5
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T12:37:26.987189+00:00
-- url     : https://prove2.me/submissions/b87b77c4-c42a-433f-b8bc-7c2ac35efea8

import Mathlib
import Definitions.hex_6a.hex_1e.Def_BurkholderDFI_ConvexPhi_Davis
set_option autoImplicit false
namespace BurkholderDFI.ConvexPhi
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma maxFnN_succ' {Ω : Type*} (g : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    BurkholderDFI.SquareFnLp.maxFnN g (n+1) ω =
      BurkholderDFI.SquareFnLp.maxFnN g n ω ⊔ ENNReal.ofReal |g (n+1) ω| := by
  unfold BurkholderDFI.SquareFnLp.maxFnN
  have : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [this, Finset.iSup_insert, sup_comm]

lemma maxFnN_ne_top' {Ω : Type*} (g : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    BurkholderDFI.SquareFnLp.maxFnN g n ω ≠ ⊤ := by
  induction n with
  | zero => simp [BurkholderDFI.SquareFnLp.maxFnN]
  | succ n ih => rw [maxFnN_succ']; exact (sup_lt_iff.2 ⟨lt_top_iff_ne_top.2 ih, ENNReal.ofReal_lt_top⟩).ne

lemma partial_bound {Ω : Type*} (f : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    (∑ k ∈ Finset.range n, ENNReal.ofReal |davisZ f (k + 1) ω|) ≤
      2 * BurkholderDFI.SquareFnLp.maxFnN (BurkholderDFI.SquareFnLp.dseq f) n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, maxFnN_succ']
    set g := BurkholderDFI.SquareFnLp.dseq f
    set m := BurkholderDFI.SquareFnLp.maxFnN g n ω with hm
    have hfin : m ≠ ⊤ := maxFnN_ne_top' g n ω
    have h2 : 2 * m = ENNReal.ofReal (2 * m.toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfin]; simp
    unfold davisZ
    simp only [Nat.add_sub_cancel]
    split_ifs with h
    · have ha : 0 ≤ |g (n+1) ω| := abs_nonneg _
      calc (∑ k ∈ Finset.range n, ENNReal.ofReal |davisZ f (k + 1) ω|) +
            ENNReal.ofReal |g (n+1) ω|
          ≤ 2 * m + ENNReal.ofReal |g (n+1) ω| := by gcongr
        _ = ENNReal.ofReal (2 * m.toReal + |g (n+1) ω|) := by
            rw [h2, ENNReal.ofReal_add (by positivity) ha]
        _ ≤ ENNReal.ofReal (2 * |g (n+1) ω|) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = 2 * ENNReal.ofReal |g (n+1) ω| := by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp
        _ ≤ 2 * (m ⊔ ENNReal.ofReal |g (n+1) ω|) := by gcongr; exact le_sup_right
    · simp only [abs_zero, ENNReal.ofReal_zero, add_zero]
      exact ih.trans (by gcongr; exact le_sup_left)

theorem main {Ω : Type*} [mΩ : MeasurableSpace Ω] (f : ℕ → Ω → ℝ) :
    ∀ ω, (∑' k : ℕ, ENNReal.ofReal |davisZ f (k + 1) ω|) ≤
      2 * BurkholderDFI.SquareFnLp.maxFn (BurkholderDFI.SquareFnLp.dseq f) ω := by
  intro ω
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => (partial_bound f ω n).trans ?_
  gcongr
  exact le_iSup (fun n => BurkholderDFI.SquareFnLp.maxFnN (BurkholderDFI.SquareFnLp.dseq f) n ω) n
end BurkholderDFI.ConvexPhi

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (f : ℕ → Ω → ℝ) :
    ∀ ω, (∑' k : ℕ, ENNReal.ofReal |BurkholderDFI.ConvexPhi.davisZ f (k + 1) ω|) ≤
      2 * BurkholderDFI.SquareFnLp.maxFn (BurkholderDFI.SquareFnLp.dseq f) ω :=
  BurkholderDFI.ConvexPhi.main f
