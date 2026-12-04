-- Prove2me | solution 1 for PrivLittlestone.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:57:53.04448+00:00
-- url     : https://prove2.me/submissions/49b067bb-ef56-4375-8e87-3576e55a2c8d

import Mathlib
import Definitions.hex_65.hex_54.Def_PrivLittlestone_potential
import Definitions.hex_6d.hex_86.Def_PrivLittlestone_gammaTerm

open PrivLittlestone

open Classical in
theorem solution {Z U : Type*} {D : ℕ} {B : ℝ} (sys : RankedCandidateSystem Z U D B)
    (η a : ℝ) (hη : 0 < η) (ha : 0 < a) (S : List Z) (u : Z) :
    (∑ g ∈ sys.C (S ++ [u]) \ sys.C S, weight sys η a (S ++ [u]) g) ≤
        gammaTerm η a B D * potential sys η a S ∧
      potential sys η a (S ++ [u]) ≤ (1 + gammaTerm η a B D) * potential sys η a S ∧
      (B * Real.exp (-a) < 1 →
        gammaTerm η a B D ≤ Real.exp η * B * Real.exp (-a) / (1 - B * Real.exp (-a))) := by
  have hN : IsInsDelNeighbor (S ++ [u]) S := Or.inr ⟨S, [], u, by simp, rfl⟩
  have wpos : ∀ (T : List Z) (h : U), 0 ≤ weight sys η a T h := fun T h => (Real.exp_pos _).le
  have hB1 := sys.one_le_B
  have hx0 : 0 < B * Real.exp (-a) := mul_pos (by linarith) (Real.exp_pos _)
  have key : ∀ g ∈ sys.C (S ++ [u]), g ∉ sys.C S →
      weight sys η a (S ++ [u]) g ≤
        Real.exp η * Real.exp (-a * ((sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g : ℕ) : ℝ)) *
          weight sys η a S (sys.F (S ++ [u]) S g) := by
    intro g hg hgn
    have hl : |((cumLoss sys (S ++ [u]) g : ℕ) : ℝ) -
        ((cumLoss sys S (sys.F (S ++ [u]) S g) : ℕ) : ℝ)| ≤ 1 := sys.F_loss _ _ hN g hg
    have hr := sys.F_rank _ _ hN g hg hgn
    unfold weight
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hr.le]
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hη.le
    linarith
  have P1 : (∑ g ∈ sys.C (S ++ [u]) \ sys.C S, weight sys η a (S ++ [u]) g) ≤
      gammaTerm η a B D * potential sys η a S := by
    have hmaps : ∀ g ∈ sys.C (S ++ [u]) \ sys.C S,
        ((sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) : U × ℕ) ∈
          sys.C S ×ˢ Finset.Icc 1 D := by
      intro g hg
      rw [Finset.mem_sdiff] at hg
      have hr := sys.F_rank _ _ hN g hg.1 hg.2
      have hD := sys.ρ_le (sys.F (S ++ [u]) S g)
      rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨sys.F_mem _ _ hN g hg.1, by omega, by omega⟩
    calc (∑ g ∈ sys.C (S ++ [u]) \ sys.C S, weight sys η a (S ++ [u]) g)
        ≤ ∑ g ∈ sys.C (S ++ [u]) \ sys.C S,
            (fun p : U × ℕ => Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S p.1)
              (sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) := by
          apply Finset.sum_le_sum
          intro g hg
          rw [Finset.mem_sdiff] at hg
          exact key g hg.1 hg.2
      _ = ∑ p ∈ sys.C S ×ˢ Finset.Icc 1 D,
            ∑ g ∈ (sys.C (S ++ [u]) \ sys.C S).filter (fun g =>
              ((sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) : U × ℕ) = p),
            (fun p : U × ℕ => Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S p.1)
              (sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ p ∈ sys.C S ×ˢ Finset.Icc 1 D,
            B ^ p.2 * (Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S p.1) := by
          apply Finset.sum_le_sum
          rintro ⟨h, j⟩ hp
          rw [Finset.mem_product, Finset.mem_Icc] at hp
          have e1 : ∀ g ∈ (sys.C (S ++ [u]) \ sys.C S).filter (fun g =>
              ((sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) : U × ℕ) = (h, j)),
              (fun p : U × ℕ => Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S p.1)
                (sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) =
              Real.exp η * Real.exp (-a * (j : ℝ)) * weight sys η a S h := by
            intro g hg
            rw [(Finset.mem_filter.mp hg).2]
          rw [Finset.sum_congr rfl e1, Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (wpos _ _))
          refine le_trans ?_ (sys.F_fiber _ _ hN h hp.1 j hp.2.1)
          have hsub : (sys.C (S ++ [u]) \ sys.C S).filter (fun g =>
              ((sys.F (S ++ [u]) S g, sys.ρ (sys.F (S ++ [u]) S g) - sys.ρ g) : U × ℕ) = (h, j)) ⊆
              (sys.C (S ++ [u])).filter
                (fun g => sys.F (S ++ [u]) S g = h ∧ sys.ρ h - sys.ρ g = j) := by
            intro g hg
            rw [Finset.mem_filter, Finset.mem_sdiff, Prod.mk.injEq] at hg
            rw [Finset.mem_filter]
            obtain ⟨⟨hg1, _⟩, hF, hj⟩ := hg
            subst hF
            exact ⟨hg1, rfl, hj⟩
          exact_mod_cast Finset.card_le_card hsub
      _ = gammaTerm η a B D * potential sys η a S := by
          unfold gammaTerm potential
          rw [Finset.sum_product, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
  refine ⟨P1, ?_, ?_⟩
  · have hsplit : (∑ g ∈ sys.C (S ++ [u]) \ sys.C S, weight sys η a (S ++ [u]) g) +
        ∑ g ∈ sys.C (S ++ [u]) ∩ sys.C S, weight sys η a (S ++ [u]) g =
        ∑ g ∈ sys.C (S ++ [u]), weight sys η a (S ++ [u]) g := by
      have h := Finset.sum_sdiff (f := fun g => weight sys η a (S ++ [u]) g)
        (Finset.inter_subset_left (s₁ := sys.C (S ++ [u])) (s₂ := sys.C S))
      rwa [Finset.sdiff_inter_self_left] at h
    have hcom : (∑ g ∈ sys.C (S ++ [u]) ∩ sys.C S, weight sys η a (S ++ [u]) g) ≤
        potential sys η a S := by
      calc (∑ g ∈ sys.C (S ++ [u]) ∩ sys.C S, weight sys η a (S ++ [u]) g)
          ≤ ∑ g ∈ sys.C (S ++ [u]) ∩ sys.C S, weight sys η a S g := by
            apply Finset.sum_le_sum
            intro g _
            have hc : ((cumLoss sys (S ++ [u]) g : ℕ) : ℝ) =
                (cumLoss sys S g : ℝ) + (sys.loss u g : ℝ) := by
              simp [cumLoss]
            unfold weight
            rw [Real.exp_le_exp, hc]
            have := mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (sys.loss u g))
            linarith
        _ ≤ ∑ g ∈ sys.C S, weight sys η a S g :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun g _ _ => wpos _ _)
    have hpot : potential sys η a (S ++ [u]) =
        ∑ g ∈ sys.C (S ++ [u]), weight sys η a (S ++ [u]) g := rfl
    rw [hpot, ← hsplit]
    linarith
  · intro hx1
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B * Real.exp (-a) := ⟨_, rfl⟩
    have hgeo : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, x ^ j = (x - x ^ (n + 1)) / (1 - x) := by
      have hne : (1 : ℝ) - x ≠ 0 := by rw [hx]; linarith
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        field_simp
        ring
    have hsum : ∑ j ∈ Finset.Icc 1 D, B ^ j * Real.exp (-a * (j : ℝ)) =
        ∑ j ∈ Finset.Icc 1 D, x ^ j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hx, mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    unfold gammaTerm
    rw [hsum, hgeo, mul_assoc, ← hx, mul_div_assoc]
    rw [← hx] at hx0 hx1
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith [pow_pos hx0 (D + 1)]) (by linarith))
      (Real.exp_pos _).le
