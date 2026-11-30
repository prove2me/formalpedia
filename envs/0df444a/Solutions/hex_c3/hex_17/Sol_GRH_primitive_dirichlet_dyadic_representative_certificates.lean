-- Prove2me | solution 1 for GRH.primitive_dirichlet_dyadic_representative_certificates
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:56:17.404343+00:00
-- url     : https://prove2.me/submissions/c9bacf5d-ea02-4c3c-9459-caa50d8d0e10
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5b.hex_ce.Thm_GRH_centered_lifted_integer_character_prefix_of_period_table
import Theorems.hex_98.hex_e2.Thm_GRH_dirichlet_rectangle_of_individual_prefix_table
import Theorems.hex_f0.hex_5f.Thm_GRH_dirichlet_rectangle_nonzero_iff_finite_grid
import Theorems.hex_6e.hex_e4.Thm_GRH_dirichlet_grid_inverse_and_reflected_cells
import Theorems.hex_34.hex_e4.Thm_GRH_quadratic_character_rectangles_at_23_29_59
import Theorems.hex_54.hex_7c.Thm_GRH_primitive_dyadic_grids_outside_signed_character_prefix_tables
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open GRH.DyadicCharacterGrid

private def signedTable {d : ℕ} (ψ : DirichletCharacter ℂ d) (a b H : ℝ) : Prop :=
  ∃ (ξ : DirichletCharacter ℤ d) (Q M R D p t v w : ℕ) (A : ℕ → ℤ) (u : ℕ → ℕ),
    ψ = ξ.ringHomComp (Int.castRingHom ℂ) ∧ 0 < Q ∧ d ∣ Q ∧ 0 < D ∧
    0 < p ∧ 0 < t ∧ 0 < w ∧ (p : ℝ) / t ≤ a ∧
    b^2 + H^2 ≤ (((v : ℝ) / w) * ((p : ℝ) / t))^2 ∧ A 0 = -1 ∧
    (∀ i : Fin Q, let j := (i.val + 1) % Q
      A j = A i.val + if j.Coprime Q then ξ (j : ZMod d) else 0) ∧
    (∀ i : Fin Q, (A i.val).natAbs ≤ R) ∧ GRH.DirichletPrefix.Table M D p t u ∧
    v * GRH.CharacterMoment.mass Q M R (fun n => (A n).natAbs) u < w * D

private lemma nonzero_of_table {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d)
    (hn : ψ ≠ 1) (a b H : ℝ) (cert : signedTable ψ a b H)
    (s : ℂ) (ha : a ≤ s.re) (hb : s.re ≤ b) (hH : |s.im| ≤ H) : ψ.LFunction s ≠ 0 := by
  obtain ⟨ξ, Q, M, R, D, p, t, v, w, A, u, rfl, hpos, hd, hD, hp, ht, hw, hx, hrect,
    hzero, hstep, hmax, hweights, hbudget⟩ := cert
  letI : NeZero Q := ⟨hpos.ne'⟩
  let χ : DirichletCharacter ℂ d := ξ.ringHomComp (Int.castRingHom ℂ)
  let η := DirichletCharacter.changeLevel hd χ
  have hη : η ≠ 1 := fun e => hn ((DirichletCharacter.changeLevel_eq_one_iff hd).1 e)
  have disk (n : ℕ) : ‖(∑ k ∈ Finset.range n, η ((k+1 : ℕ) : ZMod Q)) - 1‖ ≤
      (((A (n%Q)).natAbs : ℕ) : ℝ) / 1 := by
    change ‖(∑ k ∈ Finset.range n, DirichletCharacter.changeLevel hd
      (ξ.ringHomComp (Int.castRingHom ℂ)) ((k+1 : ℕ) : ZMod Q)) - 1‖ ≤ _
    rw [GRH.centered_lifted_integer_character_prefix_of_period_table d Q hd ξ A hzero hstep,
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, div_one]
  have lifted := GRH.dirichlet_rectangle_of_individual_prefix_table Q M R D 1 p t v w η hη
    (fun n => (A n).natAbs) u a b H hD (by decide) hp ht hw hx hrect (by simpa only [Nat.cast_one] using disk) hmax hweights
    (by simpa only [Nat.mul_one] using hbudget) s ha hb hH
  intro hzeroL
  have factor := DirichletCharacter.LFunction_changeLevel hd χ (s := s) (.inl hn)
  change χ.LFunction s = 0 at hzeroL
  rw [hzeroL, zero_mul] at factor
  exact lifted factor

/-- Supply the reduced grid from a signed period table at any multiple of the conductor.
The three explicit quadratic characters also have a directly proved first grid. -/
theorem solution
    (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (hp : ψ.IsPrimitive) (hn : ψ≠1)
    (ho : Oriented ψ) (k : ℕ)
    (hgap : ¬ GRH.DirichletPeriod.Covers d (left (0.8749570698:ℝ) (index k)) ((index k:ℝ)+1))
    (hw : ¬ GRH.DirichletPrefix.Covers d (left (0.8749570698:ℝ) (index k)) (0.8749570698:ℝ) ((index k:ℝ)+1))
    (hm : ¬ GRH.CharacterMoment.Covers d (left (0.8749570698:ℝ) (index k)) (0.8749570698:ℝ) ((index k:ℝ)+1))
    (he : ¬ GRH.WeightedEnergy.Covers d (left (0.8749570698:ℝ) (index k)) (0.8749570698:ℝ) ((index k:ℝ)+1))
    (h29 : ¬ (index k=0 ∧ d=29 ∧ (ψ 2=Complex.I ∨ ψ 2= -Complex.I))) :
    ∃ m : ℕ, Checks ψ (left (0.8749570698:ℝ) (index k)) (0.8749570698:ℝ) ((index k:ℝ)+1) m := by
  let b : ℝ := 0.8749570698
  let a := left b (index k)
  let H := (index k : ℝ) + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α := ℝ) (index k)]
  have hb : (0 : ℝ) ≤ b - 1/2 := by norm_num [b]
  have ha : (1/2 : ℝ) ≤ a := le_add_of_nonneg_right (div_nonneg hb (by linarith))
  have hab : a ≤ b := by
    have v := div_le_self hb hH
    change 1/2 + (b-1/2)/H ≤ b
    linarith
  have pack (h : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ H → ψ.LFunction z ≠ 0) :
      ∃ m : ℕ, Checks ψ a b H m := by
    obtain ⟨m, hm⟩ := (GRH.dirichlet_rectangle_nonzero_iff_finite_grid d ψ hn a b H ha hab
      (by norm_num [b]) (by linarith)).1 (fun z hz => h z hz.1.1 hz.1.2 (abs_le.mpr hz.2))
    exact ⟨m, (GRH.dirichlet_grid_inverse_and_reflected_cells ψ a b H m).2.2 hm⟩
  by_cases hquad : index k = 0 ∧ ∃ prime : Fact d.Prime,
      letI := prime
      (d = 23 ∨ d = 29 ∨ d = 59) ∧ ψ = (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)
  · obtain ⟨hk, prime, hq, rfl⟩ := hquad
    letI := prime
    apply pack
    intro z hz1 hz2 hzi
    exact ((GRH.quadratic_character_rectangles_at_23_29_59 d d hq dvd_rfl).1 z
      ((by norm_num [a, left, b, hk] : (6/7 : ℝ) ≤ a).trans hz1)
      (hz2.trans (by norm_num [b])) (hzi.trans (by norm_num [H, hk]))).1
  by_cases ht : signedTable ψ a b H
  · exact pack (nonzero_of_table ψ hn a b H ht)
  exact GRH.primitive_dyadic_grids_outside_signed_character_prefix_tables d ψ hp hn ho k hgap hw hm he h29 ht
