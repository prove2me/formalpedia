-- Prove2me | solution 1 for RevisitXor.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T06:23:17.55113+00:00
-- url     : https://prove2.me/submissions/254e2cba-09e9-4658-9643-ccf6e62631ec

import Mathlib
import Definitions.hex_72.hex_c6.Def_RevisitXor_corr
import Definitions.hex_d6.hex_53.Def_RevisitXor_xorPow
import Definitions.hex_fe.hex_e2.Def_RevisitXor_mm
import Theorems.hex_0e.hex_f1.Thm_RevisitXor_claim_1
import Theorems.hex_26.hex_4c.Thm_RevisitXor_reduction_k_two
import Theorems.hex_56.hex_44.Thm_RevisitXor_inner_form_corr

set_option autoImplicit false

open RevisitXor OAI.MatchingSmoothing

namespace RevisitXorThm1

/-! ### Signs and correlation -/

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_add_one (a : ZMod 2) : sgn (a + 1) = -sgn a := by
  have h : ∀ a : ZMod 2, (a = 0 ∧ a + 1 = 1) ∨ (a = 1 ∧ a + 1 = 0) := by decide
  rcases h a with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> simp [sgn, ZMod.val_one]

lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  fin_cases a <;> simp [sgn]

lemma abs_corr_le_one {α : Type*} [Fintype α] (f g : α → ZMod 2) : |corr f g| ≤ 1 := by
  unfold corr
  rw [abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast hpos
    rw [inv_mul_le_iff₀ hc, mul_one]
    calc |∑ x, sgn (f x + g x)| ≤ ∑ x, |sgn (f x + g x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x : α, (1 : ℝ) := by simp [abs_sgn]
      _ = Fintype.card α := by simp

lemma corr_comm {α : Type*} [Fintype α] (f g : α → ZMod 2) : corr f g = corr g f := by
  unfold corr
  simp [add_comm]

lemma corr_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f g : β → ZMod 2) :
    corr (fun a => f (e a)) (fun a => g (e a)) = corr f g := by
  unfold corr
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun b => sgn (f b + g b))

lemma corr_add_one_left {α : Type*} [Fintype α] (f g : α → ZMod 2) :
    corr (fun a => f a + 1) g = -corr f g := by
  unfold corr
  have : ∀ x, sgn (f x + 1 + g x) = -sgn (f x + g x) := fun x => by
    rw [add_right_comm, sgn_add_one]
  simp [this, Finset.sum_neg_distrib]

lemma corr_self {α : Type*} [Fintype α] [Nonempty α] (f : α → ZMod 2) : corr f f = 1 := by
  unfold corr
  have h0 : ∀ x, f x + f x = 0 := fun x => CharTwo.add_self_eq_zero (f x)
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [h0, sgn_zero, hc]

/-! ### The split `[2]^{2m} = [2]^m × [2]^m` -/

/-- The first and second halves of a point of `[2]^{m+m}`. -/
def split (m : ℕ) : Cube (m + m) ≃ Cube m × Cube m :=
  (Fin.appendEquiv m m).symm

lemma split_fst (m : ℕ) (z : Cube (m + m)) (i : Fin m) :
    (split m z).1 i = z (Fin.castAdd m i) := rfl

lemma split_snd (m : ℕ) (z : Cube (m + m)) (i : Fin m) :
    (split m z).2 i = z (Fin.natAdd m i) := rfl

/-- A pair of points of `[2]^{2m}` as a point of `([2]^m × [2]^m) × ([2]^m × [2]^m)`. -/
def split2 (m : ℕ) : (Fin 2 → Cube (m + m)) ≃ (Cube m × Cube m) × (Cube m × Cube m) :=
  (piFinTwoEquiv fun _ => Cube (m + m)).trans (Equiv.prodCongr (split m) (split m))

lemma split2_apply (m : ℕ) (z : Fin 2 → Cube (m + m)) :
    split2 m z = (split m (z 0), split m (z 1)) := rfl

/-- The quadratic polynomial `x.y' + x'.y` in the `2 · 2m` variables of `[2]^{2 · 2m}`. -/
noncomputable def innerPoly (m : ℕ) : MvPolynomial (Fin 2 × Fin (m + m)) (ZMod 2) :=
  ∑ i : Fin m,
    (MvPolynomial.X (0, Fin.castAdd m i) * MvPolynomial.X (1, Fin.natAdd m i) +
      MvPolynomial.X (1, Fin.castAdd m i) * MvPolynomial.X (0, Fin.natAdd m i))

lemma innerPoly_totalDegree (m : ℕ) : (innerPoly m).totalDegree ≤ 2 := by
  unfold innerPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]

lemma innerPoly_eval (m : ℕ) (z : Fin 2 → Cube (m + m)) :
    MvPolynomial.eval (fun ji => z ji.1 ji.2) (innerPoly m) =
      (split m (z 0)).1 ⬝ᵥ (split m (z 1)).2 + (split m (z 1)).1 ⬝ᵥ (split m (z 0)).2 := by
  simp [innerPoly, dotProduct, split_fst, split_snd, Finset.sum_add_distrib]

/-! ### A fixed-point-free involution of `[2]^m`, `m ≥ 1` -/

lemma pairing_nonempty (m : ℕ) (hm : 1 ≤ m) : Nonempty (Pairing (Cube m)) := by
  let v : Cube m := Pi.single (⟨0, hm⟩ : Fin m) 1
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hm⟩
    simp [v] at this
  refine ⟨⟨Equiv.addRight v, ?_, ?_⟩⟩
  · intro y
    funext i
    simp [add_assoc, CharTwo.add_self_eq_zero]
  · intro y h
    exact hv (by simpa using h)

/-! ### The union bound -/

/-- For `m ≥ 1` and a nonempty finite family of functions `H g`, `g ∈ S`, claim (1) gives a
matching `π` whose function `f_π` has `|corr (H g) f_π| ≤ t / M` for every `g ∈ S`, where
`t = c · log (M · |S|)`. -/
lemma exists_pairing {ι : Type*} (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hclaim : ∀ m : ℕ, 1 ≤ m → ∀ h : Cube m × Cube m → ZMod 2,
      ∀ t : ℝ, c₁ * Real.log ((2 : ℝ) ^ m) ≤ t →
        (Nat.card {π : Pairing (Cube m) // t / (2 : ℝ) ^ m ≤ corr h (mm π)} : ℝ) /
            Nat.card (Pairing (Cube m)) ≤ 2 * (2 : ℝ) ^ (-(c₂ * t)))
    (m : ℕ) (hm : 1 ≤ m) (S : Finset ι) (H : ι → Cube m × Cube m → ZMod 2) :
    ∃ π : Pairing (Cube m), ∀ g ∈ S, |corr (H g) (mm π)| ≤
      ((2 : ℝ) ^ m)⁻¹ * ((c₁ + 3 / (c₂ * Real.log 2) + 2) * Real.log ((2 : ℝ) ^ m * S.card)) := by
  classical
  have : Nonempty (Pairing (Cube m)) := pairing_nonempty m hm
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨Classical.arbitrary _, by simp⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := c₁ + 3 / (c₂ * Real.log 2) + 2 with hc
  have hcpos : 0 < c := by positivity
  have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have hM : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  set A : ℝ := (2 : ℝ) ^ m * S.card with hA
  have hA2 : 2 ≤ A := by nlinarith
  have hApos : 0 < A := by linarith
  set t : ℝ := c * Real.log A with ht
  -- `t` is in the range of claim (1)
  have hLM : Real.log ((2 : ℝ) ^ m) ≤ Real.log A :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hLM0 : 0 ≤ Real.log ((2 : ℝ) ^ m) := Real.log_nonneg (by linarith)
  have hLA : 0 < Real.log A := Real.log_pos (by linarith)
  have ht1 : c₁ * Real.log ((2 : ℝ) ^ m) ≤ t := by
    have h3 : 0 < 3 / (c₂ * Real.log 2) := by positivity
    have : c₁ ≤ c := by rw [hc]; linarith
    calc c₁ * Real.log ((2 : ℝ) ^ m) ≤ c * Real.log ((2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right this hLM0
      _ ≤ c * Real.log A := mul_le_mul_of_nonneg_left hLM hcpos.le
  -- the failure probability of one function is `δ`, and `4 |S| δ < 2`
  set δ : ℝ := 2 * (2 : ℝ) ^ (-(c₂ * t)) with hδ
  have hpow : A ^ 3 ≤ (2 : ℝ) ^ (c₂ * t) := by
    have h3 : 3 ≤ c₂ * Real.log 2 * c := by
      have : c₂ * Real.log 2 * (3 / (c₂ * Real.log 2)) = 3 := by field_simp
      have h2 : 0 ≤ c₂ * Real.log 2 * (c₁ + 2) := by positivity
      rw [hc]; nlinarith
    have : Real.log (A ^ 3) ≤ Real.log 2 * (c₂ * t) := by
      rw [Real.log_pow, ht]
      push_cast
      nlinarith
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc A ^ 3 = Real.exp (Real.log (A ^ 3)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log 2 * (c₂ * t)) := Real.exp_le_exp.mpr this
  have hδ' : (S.card : ℝ) * (2 * δ) < 1 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (c₂ * t) := Real.rpow_pos_of_pos (by norm_num) _
    have h4 : 4 * (S.card : ℝ) < (2 : ℝ) ^ (c₂ * t) := by
      have hA' : 2 * (S.card : ℝ) ≤ A := by rw [hA]; nlinarith
      have : 4 * (S.card : ℝ) < A ^ 3 := by nlinarith [sq_nonneg A, sq_nonneg (A - 2)]
      linarith
    rw [hδ, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have : (S.card : ℝ) * (2 * (2 * ((2 : ℝ) ^ (c₂ * t))⁻¹)) =
        4 * (S.card : ℝ) / (2 : ℝ) ^ (c₂ * t) := by
      field_simp; ring
    rw [this, div_lt_one hpos]
    exact h4
  -- counting
  let _ : Fintype (Pairing (Cube m)) := Fintype.ofFinite _
  have hN : (0 : ℝ) < Fintype.card (Pairing (Cube m)) := by
    exact_mod_cast Fintype.card_pos
  have hbad : ∀ h : Cube m × Cube m → ZMod 2,
      ((Finset.univ.filter fun π : Pairing (Cube m) => t / (2 : ℝ) ^ m ≤ corr h (mm π)).card : ℝ)
        ≤ Fintype.card (Pairing (Cube m)) * δ := by
    intro h
    have := hclaim m hm h t ht1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      div_le_iff₀ hN] at this
    linarith
  by_contra hno
  push Not at hno
  -- every matching is bad for some `g`, in one of the two signs
  have hcover : ∀ π : Pairing (Cube m), ∃ g ∈ S,
      t / (2 : ℝ) ^ m ≤ corr (H g) (mm π) ∨
        t / (2 : ℝ) ^ m ≤ corr (fun p => H g p + 1) (mm π) := by
    intro π
    obtain ⟨g, hg, hlt⟩ := hno π
    refine ⟨g, hg, ?_⟩
    rw [corr_add_one_left]
    have hlt' : t / (2 : ℝ) ^ m < |corr (H g) (mm π)| := by
      rw [div_eq_inv_mul]; exact hlt
    rcases lt_abs.mp hlt' with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hsub : (Finset.univ : Finset (Pairing (Cube m))) ⊆
      S.biUnion fun g =>
        (Finset.univ.filter fun π : Pairing (Cube m) => t / (2 : ℝ) ^ m ≤ corr (H g) (mm π)) ∪
        (Finset.univ.filter fun π : Pairing (Cube m) =>
          t / (2 : ℝ) ^ m ≤ corr (fun p => H g p + 1) (mm π)) := by
    intro π _
    obtain ⟨g, hg, h⟩ := hcover π
    refine Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ (by simp [h])
    · exact Finset.mem_union_right _ (by simp [h])
  have hle : (Fintype.card (Pairing (Cube m)) : ℝ) ≤
      (S.card : ℝ) * (2 * (Fintype.card (Pairing (Cube m)) * δ)) := by
    calc (Fintype.card (Pairing (Cube m)) : ℝ)
        = ((Finset.univ : Finset (Pairing (Cube m))).card : ℝ) := by simp
      _ ≤ ((S.biUnion fun g =>
            (Finset.univ.filter fun π : Pairing (Cube m) =>
              t / (2 : ℝ) ^ m ≤ corr (H g) (mm π)) ∪
            (Finset.univ.filter fun π : Pairing (Cube m) =>
              t / (2 : ℝ) ^ m ≤ corr (fun p => H g p + 1) (mm π))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ g ∈ S, (((Finset.univ.filter fun π : Pairing (Cube m) =>
              t / (2 : ℝ) ^ m ≤ corr (H g) (mm π)) ∪
            (Finset.univ.filter fun π : Pairing (Cube m) =>
              t / (2 : ℝ) ^ m ≤ corr (fun p => H g p + 1) (mm π))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ S, 2 * ((Fintype.card (Pairing (Cube m)) : ℝ) * δ) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have h1 := hbad (H g)
          have h2 := hbad (fun p => H g p + 1)
          have h3 : ((((Finset.univ.filter fun π : Pairing (Cube m) =>
              t / (2 : ℝ) ^ m ≤ corr (H g) (mm π)) ∪
            (Finset.univ.filter fun π : Pairing (Cube m) =>
              t / (2 : ℝ) ^ m ≤ corr (fun p => H g p + 1) (mm π))).card : ℕ) : ℝ) ≤
              ((Finset.univ.filter fun π : Pairing (Cube m) =>
                t / (2 : ℝ) ^ m ≤ corr (H g) (mm π)).card : ℝ) +
              ((Finset.univ.filter fun π : Pairing (Cube m) =>
                t / (2 : ℝ) ^ m ≤ corr (fun p => H g p + 1) (mm π)).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          linarith
      _ = (S.card : ℝ) * (2 * (Fintype.card (Pairing (Cube m)) * δ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith

end RevisitXorThm1

open RevisitXorThm1 in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, Even n → Even k → ∀ S : Finset (Cube n → ZMod 2),
      ∃ f : Cube n → ZMod 2,
        (∀ g ∈ S, corr f g ≤
          ((2 : ℝ) ^ (n / 2))⁻¹ * (c * Real.log ((2 : ℝ) ^ (n / 2) * S.card))) ∧
        (2 ≤ n → ∀ g ∈ S, |corr f g| ≤
          ((2 : ℝ) ^ (n / 2))⁻¹ * (c * Real.log ((2 : ℝ) ^ (n / 2) * S.card))) ∧
        ∃ p : MvPolynomial (Fin k × Fin n) (ZMod 2), p.totalDegree ≤ 2 ∧
          (((2 : ℝ) ^ (n / 2))⁻¹) ^ (k / 2) ≤
            corr (xorPow f k) (fun x => MvPolynomial.eval (fun ji => x ji.1 ji.2) p) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hclaim⟩ := claim_1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨c₁ + 3 / (c₂ * Real.log 2) + 2, by positivity, ?_⟩
  intro n k hn hk S
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · -- `n = 0`: the cube is a point
    have hc2 : (2 : ℝ) ≤ c₁ + 3 / (c₂ * Real.log 2) + 2 := by
      have : 0 < 3 / (c₂ * Real.log 2) := by positivity
      linarith
    have hpoly : ∀ f : Cube 0 → ZMod 2, ∃ p : MvPolynomial (Fin k × Fin 0) (ZMod 2),
        p.totalDegree ≤ 2 ∧ (((2 : ℝ) ^ (0 / 2))⁻¹) ^ (k / 2) ≤
          corr (xorPow f k) (fun x => MvPolynomial.eval (fun ji => x ji.1 ji.2) p) := by
      intro f
      refine ⟨0, by simp, ?_⟩
      have hx : ∀ x : Fin k → Cube 0, xorPow f k x = 0 := by
        intro x
        have : ∀ j, f (x j) = f 0 := fun j => congrArg f (Subsingleton.elim _ _)
        simp only [xorPow, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [(ZMod.natCast_eq_zero_iff_even).mpr hk, zero_mul]
      have h1 : corr (xorPow f k) (fun x => MvPolynomial.eval (fun ji => x ji.1 ji.2)
          (0 : MvPolynomial (Fin k × Fin 0) (ZMod 2))) = 1 := by
        have : (xorPow f k) = fun x => MvPolynomial.eval (fun ji => x ji.1 ji.2)
            (0 : MvPolynomial (Fin k × Fin 0) (ZMod 2)) := by
          funext x; simp [hx]
        rw [this]
        exact corr_self _
      rw [h1]
      simp
    by_cases hS : 2 ≤ S.card
    · refine ⟨0, ?_, by omega, hpoly 0⟩
      intro g _
      have h1 : corr (0 : Cube 0 → ZMod 2) g ≤ 1 := (abs_le.mp (abs_corr_le_one _ _)).2
      have hlog : Real.log 2 ≤ Real.log (S.card : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hS)
      have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      simp only [Nat.zero_div, pow_zero, inv_one, one_mul]
      nlinarith
    · have hS1 : S.card ≤ 1 := by omega
      obtain ⟨g₀, hg₀⟩ := Finset.card_le_one_iff_subset_singleton.mp hS1
      refine ⟨fun x => g₀ x + 1, ?_, by omega, hpoly _⟩
      intro g hg
      have hgg : g = g₀ := by simpa using hg₀ hg
      subst hgg
      have hlog : Real.log (S.card : ℝ) = 0 := by
        interval_cases h : S.card <;> simp
      rw [corr_add_one_left, corr_self]
      simp only [Nat.zero_div, pow_zero, inv_one, one_mul, hlog, mul_zero]
      norm_num
  · -- `n = 2m` with `m ≥ 1`
    obtain ⟨m, rfl⟩ := hn
    obtain ⟨j, rfl⟩ := even_iff_two_dvd.mp hk
    have hm : 1 ≤ m := by omega
    have hnm : (m + m) / 2 = m := by omega
    have hkj : 2 * j / 2 = j := by omega
    obtain ⟨π, hπ⟩ := exists_pairing c₁ c₂ hc₁ hc₂ hclaim m hm S
      (fun g p => g ((split m).symm p))
    refine ⟨fun z => mm π (split m z), ?_, ?_, ?_⟩
    · intro g hg
      rw [hnm]
      refine (le_abs_self _).trans ?_
      have := hπ g hg
      rw [corr_comm, ← corr_comp_equiv (split m)] at this
      simpa using this
    · intro _ g hg
      rw [hnm]
      have := hπ g hg
      rw [corr_comm, ← corr_comp_equiv (split m)] at this
      simpa using this
    · obtain ⟨p, hp, hpc⟩ := reduction_k_two (fun z => mm π (split m z)) (innerPoly m)
        (innerPoly_totalDegree m) j
      refine ⟨p, hp, ?_⟩
      rw [hpc, hnm, hkj]
      have hinner := inner_form_corr m π
      rw [← corr_comp_equiv (split2 m)] at hinner
      have hEq : corr (xorPow (fun z => mm π (split m z)) 2)
          (fun x => MvPolynomial.eval (fun ji => x ji.1 ji.2) (innerPoly m)) = 1 / (2 : ℝ) ^ m := by
        rw [← hinner]
        congr 1
        · funext z
          simp [xorPow, Fin.sum_univ_two, split2_apply]
        · funext z
          rw [innerPoly_eval, split2_apply]
      rw [hEq]
      simp
