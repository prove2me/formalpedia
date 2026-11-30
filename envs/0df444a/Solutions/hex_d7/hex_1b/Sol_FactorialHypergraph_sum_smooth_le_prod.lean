-- Prove2me | solution 1 for FactorialHypergraph.sum_smooth_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:36.808653+00:00
-- url     : https://prove2.me/submissions/9c4630b5-2b8f-445a-b352-15bcc4d546ac

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) (N E : ℕ)
    (hE : N < 2 ^ (E + 1)) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ P), f m
        ≤ ∏ p ∈ P, ∑ e ∈ Finset.range (E + 1), f (p ^ e) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ (∅ : Finset ℕ))
        ⊆ {1} := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty] at hm
      have hpf : m.primeFactors = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq; exact hm.2 q hq
      rcases Nat.primeFactors_eq_empty.mp hpf with h | h
      · omega
      · simp [h]
    calc ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ (∅ : Finset ℕ)), f m
        ≤ ∑ m ∈ ({1} : Finset ℕ), f m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf0 i)
      _ = 1 := by simp [hf1]
  | insert p P hpP ih =>
    intro hprime
    have hp : p.Prime := hprime p (Finset.mem_insert_self p P)
    have hP : ∀ q ∈ P, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have ihP := ih hP
    set B := (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ P) with hB
    set A := (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ insert p P) with hA
    set ι : ℕ → ℕ × ℕ := fun m => (m.factorization p, m / p ^ m.factorization p) with hι
    set F : ℕ × ℕ → ℝ := fun x => f (p ^ x.1) * f x.2 with hF
    have hkey : ∀ m ∈ A, ι m ∈ Finset.range (E + 1) ×ˢ B ∧ F (ι m) = f m := by
      intro m hm
      simp only [hA, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmN⟩, hmp⟩ := hm
      have hm0 : m ≠ 0 := by omega
      set e := m.factorization p with he
      have hsplit : p ^ e * (m / p ^ e) = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have hcop : Nat.Coprime (p ^ e) (m / p ^ e) :=
        Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hm0)
      have hfm : f m = f (p ^ e) * f (m / p ^ e) := by
        conv_lhs => rw [← hsplit]
        exact hmul _ _ hcop
      have hple : p ^ e ≤ m := Nat.ordProj_le p hm0
      have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have heE : e < E + 1 := by
        have h1 : (2 : ℕ) ^ e < 2 ^ (E + 1) :=
          lt_of_le_of_lt (le_trans h2e (le_trans hple hmN)) hE
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
      have hmc0 : m / p ^ e ≠ 0 := (Nat.ordCompl_pos p hm0).ne'
      have hmcdvd : m / p ^ e ∣ m := Nat.ordCompl_dvd m p
      have hmcN : m / p ^ e ≤ N :=
        le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hmcdvd) hmN
      have hmcB : m / p ^ e ∈ B := by
        simp only [hB, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hmc0, hmcN⟩, ?_⟩
        intro q hq
        have hqm : q ∈ m.primeFactors := Nat.primeFactors_mono hmcdvd hm0 hq
        rcases Finset.mem_insert.mp (hmp q hqm) with rfl | h
        · exact absurd (Nat.dvd_of_mem_primeFactors hq) (Nat.not_dvd_ordCompl hp hm0)
        · exact h
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr heE, hmcB⟩, hfm.symm⟩
    have hinj : Set.InjOn ι ↑A := by
      intro x _ y _ hxy
      have e1 : p ^ x.factorization p * (x / p ^ x.factorization p) = x :=
        Nat.ordProj_mul_ordCompl_eq_self x p
      have e2 : p ^ y.factorization p * (y / p ^ y.factorization p) = y :=
        Nat.ordProj_mul_ordCompl_eq_self y p
      simp only [hι, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      rw [h1] at h2
      calc x = p ^ y.factorization p * (x / p ^ y.factorization p) := by rw [← h1]; exact e1.symm
        _ = p ^ y.factorization p * (y / p ^ y.factorization p) := by rw [h2]
        _ = y := e2
    calc ∑ m ∈ A, f m = ∑ m ∈ A, F (ι m) := Finset.sum_congr rfl (fun m hm => (hkey m hm).2.symm)
      _ = ∑ x ∈ A.image ι, F x := (Finset.sum_image hinj).symm
      _ ≤ ∑ x ∈ Finset.range (E + 1) ×ˢ B, F x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => mul_nonneg (hf0 _) (hf0 _))
          intro x hx
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
          exact (hkey m hm).1
      _ = (∑ e ∈ Finset.range (E + 1), f (p ^ e)) * ∑ m ∈ B, f m := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp only [hF]
          rw [Finset.mul_sum]
      _ ≤ (∑ e ∈ Finset.range (E + 1), f (p ^ e))
            * ∏ q ∈ P, ∑ e ∈ Finset.range (E + 1), f (q ^ e) :=
          mul_le_mul_of_nonneg_left ihP (Finset.sum_nonneg (fun e _ => hf0 _))
      _ = ∏ q ∈ insert p P, ∑ e ∈ Finset.range (E + 1), f (q ^ e) := by
          rw [Finset.prod_insert hpP]
end FactorialHypergraph
