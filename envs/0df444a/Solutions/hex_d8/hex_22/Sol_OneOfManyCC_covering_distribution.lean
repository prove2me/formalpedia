-- Prove2me | solution 1 for OneOfManyCC.covering_distribution
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:42:52.332427+00:00
-- url     : https://prove2.me/submissions/fe7f49b7-15bd-46af-a7e6-89b76b538af8

import Mathlib
import Definitions.hex_42.hex_fe.Def_OneOfManyCC_Solvable
import Definitions.hex_66.hex_e1.Def_OneOfManyCC_mass
import Theorems.hex_eb.hex_3b.Thm_OneOfManyCC_lemma_3_6
import Theorems.hex_b9.hex_83.Thm_OneOfManyCC_lemma_5_2

section
namespace OneOfManyCC
namespace Dev.Cover

theorem mass_sum {A B : Type} [Fintype A] [Fintype B] (π : A ⊕ B → ℝ) (S : Set (A ⊕ B)) :
    mass π S = mass (fun x => π (Sum.inl x)) {x | Sum.inl x ∈ S}
      + mass (fun y => π (Sum.inr y)) {y | Sum.inr y ∈ S} := by
  unfold mass
  rw [Fintype.sum_sum_type]
  simp [Set.indicator]

theorem mass_div {A : Type} [Fintype A] (μ : A → ℝ) (a : ℝ) (S : Set A) :
    mass (fun x => μ x / a) S = mass μ S / a := by
  unfold mass
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S <;> simp [Set.indicator, h]

theorem mass_le_one {A : Type} [Fintype A] (μ : A → ℝ) (hμ : μ ∈ stdSimplex ℝ A) (S : Set A) :
    mass μ S ≤ 1 := by
  unfold mass
  rw [← hμ.2]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : x ∈ S <;> simp [Set.indicator, h, hμ.1 x]

theorem mass_univ {A : Type} [Fintype A] (μ : A → ℝ) :
    mass μ Set.univ = ∑ x, μ x := by
  simp [mass]

theorem mass_empty {A : Type} [Fintype A] (μ : A → ℝ) :
    mass μ ∅ = 0 := by
  simp [mass]

theorem arith (a s t ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ha1 : a < 1 / 2 + ε / 4)
    (ha2 : 1 - a < 1 / 2 + ε / 4) (hs : s ≤ 1) (ht : t ≤ 1) (hst : 1 + ε ≤ s + t) :
    1 / 2 + ε / 4 ≤ a * s + (1 - a) * t := by
  rcases le_total s t with h | h
  · have h1 := mul_nonneg (by linarith : (0:ℝ) ≤ ε / 4 - (a - 1/2)) (sub_nonneg.2 h)
    have h2 := mul_nonneg hε0.le (by linarith : (0:ℝ) ≤ 1 - ε - (t - s))
    nlinarith [sq_nonneg ε]
  · have h1 := mul_nonneg (by linarith : (0:ℝ) ≤ ε / 4 + (a - 1/2)) (sub_nonneg.2 h)
    have h2 := mul_nonneg hε0.le (by linarith : (0:ℝ) ≤ 1 - ε - (s - t))
    nlinarith [sq_nonneg ε]

end Dev.Cover

theorem chk_covering_distribution {A B O : Type} [Fintype A] [Fintype B] [Fintype O]
    (R : A → B → O → Prop) (hR : IsTotal R) (k : ℕ) (hk₁ : 1 ≤ k)
    (hk : k ≤ min (Fintype.card A) (Fintype.card B)) :
    ∃ Λ ∈ stdSimplex ℝ (SolvableRect k R),
      (∀ x : A, 1 / 2 + (k : ℝ)⁻¹ ^ 2 / 4 ≤ mass Λ {r | x ∈ r.1.1}) ∧
      (∀ y : B, 1 / 2 + (k : ℝ)⁻¹ ^ 2 / 4 ≤ mass Λ {r | y ∈ r.1.2}) := by
  classical
  have hkA : 1 ≤ Fintype.card A := hk₁.trans (hk.trans (min_le_left _ _))
  have hkB : 1 ≤ Fintype.card B := hk₁.trans (hk.trans (min_le_right _ _))
  haveI : Nonempty A := Fintype.card_pos_iff.mp hkA
  haveI : Nonempty B := Fintype.card_pos_iff.mp hkB
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨o₀, -⟩ := hR a₀ b₀
  have hεpos : 0 < (k : ℝ)⁻¹ ^ 2 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk₁
    positivity
  have hεle : (k : ℝ)⁻¹ ^ 2 ≤ 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
    have h1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    have h2 : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
    nlinarith
  set ε : ℝ := (k : ℝ)⁻¹ ^ 2 with hε
  have solvA : Solvable k R Set.univ (∅ : Set B) := by
    refine ⟨Protocol.leaf o₀, Nat.zero_le _ |>.trans' (by simp [Protocol.depth]), ?_⟩
    intro x _ y hy; exact absurd hy (Set.notMem_empty y)
  have solvB : Solvable k R (∅ : Set A) Set.univ := by
    refine ⟨Protocol.leaf o₀, Nat.zero_le _ |>.trans' (by simp [Protocol.depth]), ?_⟩
    intro x hx; exact absurd hx (Set.notMem_empty x)
  haveI : Nonempty (SolvableRect k R) := ⟨(Subtype.mk (Set.univ, ∅) solvA : SolvableRect k R)⟩
  let C : SolvableRect k R → A ⊕ B → Prop :=
    fun r z => Sum.elim (fun x => x ∈ r.1.1) (fun y => y ∈ r.1.2) z
  have key : ∀ π ∈ stdSimplex ℝ (A ⊕ B), ∃ r : SolvableRect k R,
      1 / 2 + ε / 4 ≤ mass π {z | C r z} := by
    intro π hπ
    have hmass : ∀ r : SolvableRect k R, mass π {z | C r z} =
        mass (fun x => π (Sum.inl x)) r.1.1 + mass (fun y => π (Sum.inr y)) r.1.2 := by
      intro r
      rw [Dev.Cover.mass_sum]
      rfl
    set a : ℝ := ∑ x, π (Sum.inl x) with ha
    set b : ℝ := ∑ y, π (Sum.inr y) with hb
    have hab : a + b = 1 := by
      have := hπ.2
      rw [Fintype.sum_sum_type] at this
      exact this
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => hπ.1 _
    have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hπ.1 _
    by_cases h1 : 1 / 2 + ε / 4 ≤ a
    · refine ⟨(Subtype.mk (Set.univ, ∅) solvA : SolvableRect k R), le_of_le_of_eq ?_ (hmass _).symm⟩
      show _ ≤ mass _ Set.univ + mass _ ∅
      rw [Dev.Cover.mass_univ, Dev.Cover.mass_empty]
      linarith
    by_cases h2 : 1 / 2 + ε / 4 ≤ b
    · refine ⟨(Subtype.mk (∅, Set.univ) solvB : SolvableRect k R), le_of_le_of_eq ?_ (hmass _).symm⟩
      show _ ≤ mass _ ∅ + mass _ Set.univ
      rw [Dev.Cover.mass_univ, Dev.Cover.mass_empty]
      linarith
    push_neg at h1 h2
    have hapos : 0 < a := by linarith
    have hbpos : 0 < b := by linarith
    have hμ : (fun x => π (Sum.inl x) / a) ∈ stdSimplex ℝ A := by
      refine ⟨fun x => div_nonneg (hπ.1 _) hapos.le, ?_⟩
      rw [← Finset.sum_div]; exact div_self hapos.ne'
    have hν : (fun y => π (Sum.inr y) / b) ∈ stdSimplex ℝ B := by
      refine ⟨fun x => div_nonneg (hπ.1 _) hbpos.le, ?_⟩
      rw [← Finset.sum_div]; exact div_self hbpos.ne'
    obtain ⟨A', B', hs, hge⟩ := OneOfManyCC.lemma_5_2 R hR k hk₁ hk _ hμ _ hν
    refine ⟨(Subtype.mk (A', B') hs : SolvableRect k R), le_of_le_of_eq ?_ (hmass _).symm⟩
    show _ ≤ mass _ A' + mass _ B'
    have e1 := Dev.Cover.mass_div (fun x => π (Sum.inl x)) a A'
    have e2 := Dev.Cover.mass_div (fun y => π (Sum.inr y)) b B'
    have s1 := Dev.Cover.mass_le_one _ hμ A'
    have t1 := Dev.Cover.mass_le_one _ hν B'
    set s := mass (fun x => π (Sum.inl x) / a) A' with hs'
    set t := mass (fun y => π (Sum.inr y) / b) B' with ht'
    have eA : mass (fun x => π (Sum.inl x)) A' = a * s := by
      rw [e1]; field_simp
    have eB : mass (fun y => π (Sum.inr y)) B' = b * t := by
      rw [e2]; field_simp
    rw [eA, eB]
    have hb' : b = 1 - a := by linarith
    rw [hb']
    exact Dev.Cover.arith a s t ε hεpos hεle h1 (by linarith) s1 t1 hge
  obtain ⟨Λ, hΛ, hz⟩ := OneOfManyCC.lemma_3_6 C (1 / 2 + ε / 4) key
  exact ⟨Λ, hΛ, fun x => hz (Sum.inl x), fun y => hz (Sum.inr y)⟩

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_covering_distribution := @OneOfManyCC.chk_covering_distribution
