-- Prove2me | solution 1 for PegProtect.Equilibrium.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:51:22.554158+00:00
-- url     : https://prove2.me/submissions/86655681-be31-46bb-a689-d1bd751a0698

import Mathlib
import Definitions.hex_8c.hex_42.Def_PegProtect_Equilibrium_Model

open PegProtect.Equilibrium

lemma pegprotect_geom_hasSum (ω : ℝ) (h0 : 0 ≤ ω) (h1 : ω < 1) :
    HasSum (fun k : ℤ => ω ^ k.natAbs) ((1 + ω) / (1 - ω)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have hpos : HasSum (fun n : ℕ => ω ^ ((n : ℤ)).natAbs) (1 - ω)⁻¹ := by
    simpa using hg
  have hneg : HasSum (fun n : ℕ => ω ^ (-((n : ℤ) + 1)).natAbs) (ω * (1 - ω)⁻¹) := by
    have := hg.mul_left ω
    refine this.congr_fun ?_
    intro n
    have e : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [e, pow_succ, mul_comm]
  have h := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => ω ^ k.natAbs) hpos hneg
  have e : (1 - ω)⁻¹ + ω * (1 - ω)⁻¹ = (1 + ω) / (1 - ω) := by ring
  rw [e] at h
  exact h

lemma pegprotect_q_hasSum (ω : ℝ) (h0 : 0 ≤ ω) (h1 : ω < 1) : HasSum (q ω) 1 := by
  have h := (pegprotect_geom_hasSum ω h0 h1).mul_left ((1 - ω) / (1 + ω))
  have : (1 - ω) ≠ 0 := by linarith
  have : (1 + ω) ≠ 0 := by linarith
  have e : (1 - ω) / (1 + ω) * ((1 + ω) / (1 - ω)) = 1 := by field_simp
  rw [e] at h
  exact h

lemma pegprotect_seq (ω : ℝ) (a : ℕ → ℝ)
    (hrec : ∀ n, a (n + 2) - a (n + 1) = ω * (a (n + 1) - a n))
    (hlim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    ∀ n, a n = a 0 * ω ^ n := by
  have hconst : ∀ n, a (n + 1) - ω * a n = a 1 - ω * a 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih]; have := hrec n; linarith
  have hlim2 : Filter.Tendsto (fun n => a (n + 1) - ω * a n) Filter.atTop (nhds (0 - ω * 0)) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).2 hlim).sub (hlim.const_mul ω)
  simp only [hconst, sub_zero, mul_zero] at hlim2
  have he : a 1 - ω * a 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim2
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have := hconst n
    rw [pow_succ, ← mul_assoc, ← ih]
    linarith

theorem solution (ω : ℝ) (h0 : 0 < ω) (h1 : ω < 1) :
    IsDistribution (q ω) ∧ T ω (q ω) = q ω ∧
    ∀ p : ℤ → ℝ, IsDistribution p → T ω p = p → p = q ω := by
  have hq := pegprotect_q_hasSum ω h0.le h1
  refine ⟨⟨fun k => ?_, hq⟩, ?_, ?_⟩
  · unfold q
    have : 0 < 1 + ω := by linarith
    have : 0 ≤ 1 - ω := by linarith
    positivity
  · funext k
    unfold T q
    split_ifs with hk hk0
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
      rcases m with _ | m
      · simp
        ring
      · have e1 : (-(((m + 1 : ℕ) : ℤ) + 1) + 1).natAbs = m + 1 := by omega
        have e2 : (-(((m + 1 : ℕ) : ℤ) + 1)).natAbs = m + 2 := by omega
        have e3 : (-(((m + 1 : ℕ) : ℤ) + 1) - 1).natAbs = m + 3 := by omega
        rw [e1, e2, e3]
        have : (1 + ω) ≠ 0 := by linarith
        field_simp
        ring
    · subst hk0
      simp
      ring
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      rcases m with _ | m
      · simp
        ring
      · have e1 : (((m + 1 : ℕ) : ℤ) + 1 + 1).natAbs = m + 3 := by omega
        have e2 : (((m + 1 : ℕ) : ℤ) + 1).natAbs = m + 2 := by omega
        have e3 : (((m + 1 : ℕ) : ℤ) + 1 - 1).natAbs = m + 1 := by omega
        rw [e1, e2, e3]
        have : (1 + ω) ≠ 0 := by linarith
        field_simp
        ring
  · rintro p ⟨-, hp⟩ hT
    have hs : Summable p := hp.summable
    have hfix : ∀ k, T ω p k = p k := fun k => congrFun hT k
    have hposlim : Filter.Tendsto (fun n : ℕ => p n) Filter.atTop (nhds 0) :=
      (hs.comp_injective Nat.cast_injective).tendsto_atTop_zero
    have hneglim : Filter.Tendsto (fun n : ℕ => p (-(n : ℤ))) Filter.atTop (nhds 0) :=
      (hs.comp_injective (fun a b h => by simpa using h)).tendsto_atTop_zero
    have hpos := pegprotect_seq ω (fun n : ℕ => p n) (fun n => by
      have h := hfix ((n : ℤ) + 1)
      unfold T at h
      rw [if_neg (by omega), if_neg (by omega)] at h
      push_cast
      have e1 : ((n : ℤ) + 1 + 1) = (n : ℤ) + 2 := by ring
      have e2 : ((n : ℤ) + 1 - 1) = (n : ℤ) := by ring
      rw [e1, e2] at h
      linarith) hposlim
    have hneg := pegprotect_seq ω (fun n : ℕ => p (-(n : ℤ))) (fun n => by
      have h := hfix (-((n : ℤ) + 1))
      unfold T at h
      rw [if_pos (by omega)] at h
      push_cast
      have e1 : (-((n : ℤ) + 1) + 1) = -(n : ℤ) := by ring
      have e2 : (-((n : ℤ) + 1) - 1) = -((n : ℤ) + 2) := by ring
      rw [e1, e2] at h
      linarith) hneglim
    simp only [Nat.cast_zero, neg_zero] at hpos hneg
    have hform : p = fun k => p 0 * ω ^ k.natAbs := by
      funext k
      rcases Int.natAbs_eq k with hk | hk
      · have : p ((k.natAbs : ℕ) : ℤ) = p 0 * ω ^ k.natAbs := hpos k.natAbs
        rw [← hk] at this
        exact this
      · have : p (-((k.natAbs : ℕ) : ℤ)) = p 0 * ω ^ k.natAbs := hneg k.natAbs
        rw [← hk] at this
        exact this
    have hsum := (pegprotect_geom_hasSum ω h0.le h1).mul_left (p 0)
    rw [← hform] at hsum
    have h1' := hp.unique hsum
    have hne : (1 - ω) ≠ 0 := by linarith
    have hne' : (1 + ω) ≠ 0 := by linarith
    have hp0 : p 0 = (1 - ω) / (1 + ω) := by
      field_simp
      field_simp at h1'
      linarith
    rw [hform]
    funext k
    simp [q, hp0]
