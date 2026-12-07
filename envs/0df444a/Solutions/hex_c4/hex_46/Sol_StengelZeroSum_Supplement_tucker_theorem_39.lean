-- Prove2me | solution 1 for StengelZeroSum.Supplement.tucker_theorem_39
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:29:52.224215+00:00
-- url     : https://prove2.me/submissions/3f10849b-1df1-4818-ae88-aeb2d4dddaa1

import Mathlib
import Definitions.hex_91.hex_4b.Def_StengelZeroSum_Supplement_Tucker39

open Matrix

open StengelZeroSum
open StengelZeroSum.Supplement

/-- **Tucker's Theorem (39)**, von Stengel, *Zero-Sum Games and Linear Programming Duality*, arXiv:2205.11196v6, Proposition 9, eq. (39), p.15 ("Tucker's Theorem"):
for every `A ∈ ℝ^{m×n}`,
`∃ y ∈ ℝ^m, x ∈ ℝ^n : y⊤A ≥ 0⊤, x ≥ 0, Ax = 0, x⊤ + y⊤A > 0⊤`.

**Formalization Note** The conclusion is the definition `Tucker39 A` (componentwise
inequalities; `x⊤ + y⊤A > 0⊤` strict in every component). `0 < m`, `0 < n` are the standing
assumption (p.4). -/
theorem solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) : Tucker39 A := by
      classical
      let P : Fin n → Prop := fun j => ∃ x : Fin n → ℝ, 0 ≤ x ∧ A *ᵥ x = 0 ∧ 0 < x j
      let xs : Fin n → Fin n → ℝ := fun j => if h : P j then h.choose else 0
      have hxs_nn : ∀ j, 0 ≤ xs j := by
        intro j
        by_cases h : P j
        · simp only [xs, dif_pos h]; exact h.choose_spec.1
        · simp only [xs, dif_neg h]; exact le_refl _
      have hxs_ker : ∀ j, A *ᵥ xs j = 0 := by
        intro j
        by_cases h : P j
        · simp only [xs, dif_pos h]; exact h.choose_spec.2.1
        · simp only [xs, dif_neg h]; exact mulVec_zero A
      have hxs_pos : ∀ j, P j → 0 < xs j j := by
        intro j h
        simp only [xs, dif_pos h]; exact h.choose_spec.2.2
      let xstar : Fin n → ℝ := ∑ j, xs j
      have hxstar_app : ∀ k, xstar k = ∑ j, xs j k := by
        intro k; simp [xstar, Finset.sum_apply]
      have hxstar_nn : ∀ k, 0 ≤ xstar k := by
        intro k; rw [hxstar_app]; exact Finset.sum_nonneg (fun j _ => hxs_nn j k)
      have hxstar_ker : A *ᵥ xstar = 0 := by
        simp only [xstar, mulVec_sum, hxs_ker, Finset.sum_const_zero]
      have hxstar_pos : ∀ k, P k → 0 < xstar k := by
        intro k hk; rw [hxstar_app]
        exact Finset.sum_pos' (fun j _ => hxs_nn j k) ⟨k, Finset.mem_univ _, hxs_pos k hk⟩
      -- the sets
      let K : Set (Fin n → ℝ) := stdSimplex ℝ (Fin n) ∩ {z | ∀ k, P k → z k = 0}
      let S : Set (Fin m → ℝ) := (fun z => A *ᵥ z) '' K
      let L : Submodule ℝ (Fin m → ℝ) :=
        { carrier := {v | ∃ c : Fin n → ℝ, (∀ k, ¬ P k → c k = 0) ∧ A *ᵥ c = v}
          add_mem' := by
            rintro a b ⟨c1, h1, rfl⟩ ⟨c2, h2, rfl⟩
            exact ⟨c1 + c2, fun k hk => by simp [h1 k hk, h2 k hk], mulVec_add _ _ _⟩
          zero_mem' := ⟨0, fun k _ => rfl, mulVec_zero _⟩
          smul_mem' := by
            rintro t a ⟨c, h, rfl⟩
            exact ⟨t • c, fun k hk => by simp [h k hk], mulVec_smul _ _ _⟩ }
      have hKconv : Convex ℝ K := by
        refine (convex_stdSimplex ℝ (Fin n)).inter ?_
        intro a ha b hb s t hs ht hst k hk
        simp [ha k hk, hb k hk]
      have hKcomp : IsCompact K := by
        refine (isCompact_stdSimplex ℝ (Fin n)).inter_right ?_
        have : {z : Fin n → ℝ | ∀ k, P k → z k = 0} = ⋂ k, ⋂ (_ : P k), {z | z k = 0} := by
          ext z; simp
        rw [this]
        exact isClosed_iInter fun k => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply k) continuous_const
      have hSconv : Convex ℝ S := hKconv.linear_image (A.mulVecLin)
      have hScomp : IsCompact S := hKcomp.image (by fun_prop)
      have hLconv : Convex ℝ (L : Set (Fin m → ℝ)) := L.convex
      have hLclosed : IsClosed (L : Set (Fin m → ℝ)) := L.closed_of_finiteDimensional
      have hdisj : Disjoint S (L : Set (Fin m → ℝ)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨z, ⟨⟨hz0, hz1⟩, hzP⟩, rfl⟩ ⟨c, hc, hcz⟩
        -- build x
        let t : ℝ := ∑ j, |c j| / xstar j
        have ht0 : 0 ≤ t := Finset.sum_nonneg (fun j _ => div_nonneg (abs_nonneg _) (hxstar_nn j))
        have htj : ∀ j, P j → |c j| ≤ t * xstar j := by
          intro j hj
          have h1 : |c j| / xstar j ≤ t :=
            Finset.single_le_sum (f := fun j => |c j| / xstar j)
              (fun j _ => div_nonneg (abs_nonneg _) (hxstar_nn j)) (Finset.mem_univ j)
          rwa [div_le_iff₀ (hxstar_pos j hj)] at h1
        let x : Fin n → ℝ := z - c + t • xstar
        have hx0 : 0 ≤ x := by
          intro k
          simp only [x, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          by_cases hk : P k
          · rw [hzP k hk]
            have := htj k hk
            have := le_abs_self (c k)
            linarith
          · rw [hc k hk]
            have := mul_nonneg ht0 (hxstar_nn k)
            linarith [hz0 k]
        have hAx : A *ᵥ x = 0 := by
          simp only [x, mulVec_add, mulVec_sub, mulVec_smul, hxstar_ker, hcz, sub_self, smul_zero,
            add_zero]
        obtain ⟨k, hk⟩ : ∃ k, 0 < z k := by
          by_contra hcon
          push_neg at hcon
          have : ∑ k, z k ≤ 0 := Finset.sum_nonpos (fun k _ => hcon k)
          linarith
        have hPk : P k := by
          refine ⟨x, hx0, hAx, ?_⟩
          have hnP : ¬ P k := fun h => by rw [hzP k h] at hk; exact lt_irrefl _ hk
          simp only [x, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc k hnP]
          have := mul_nonneg ht0 (hxstar_nn k)
          linarith
        rw [hzP k hPk] at hk; exact lt_irrefl _ hk
      obtain ⟨f, u, v, hfS, huv, hfL⟩ :=
        geometric_hahn_banach_compact_closed hSconv hScomp hLconv hLclosed hdisj
      have hv : v < 0 := by simpa using hfL 0 L.zero_mem
      have hfL' : ∀ w ∈ L, f w ≤ 0 := by
        intro w hw
        by_contra hcon
        push_neg at hcon
        have := hfL ((v / f w) • w) (L.smul_mem _ hw)
        rw [map_smul, smul_eq_mul] at this
        have : (v / f w) * f w = v := by field_simp
        linarith
      let y : Fin m → ℝ := fun i => -f (Pi.single i 1)
      have hy : ∀ w, y ⬝ᵥ w = -f w := by
        intro w
        have hw : w = ∑ i, w i • Pi.single i (1:ℝ) := by
          ext k; simp [Pi.single_apply]
        conv_rhs => rw [hw]
        simp [y, dotProduct, map_sum, Finset.sum_neg_distrib, mul_comm]
      have hyA : ∀ j, (y ᵥ* A) j = -f (A *ᵥ Pi.single j 1) := by
        intro j
        rw [← hy, dotProduct_mulVec]
        simp
      have hcolS : ∀ j, ¬ P j → A *ᵥ Pi.single j 1 ∈ S := by
        intro j hj
        refine ⟨Pi.single j 1, ⟨single_mem_stdSimplex ℝ j, ?_⟩, rfl⟩
        intro k hk
        have : k ≠ j := fun h => hj (h ▸ hk)
        simp [this]
      have hcolL : ∀ j, P j → A *ᵥ Pi.single j 1 ∈ L := by
        intro j hj
        refine ⟨Pi.single j 1, ?_, rfl⟩
        intro k hk
        have : k ≠ j := fun h => hk (h ▸ hj)
        simp [this]
      refine ⟨y, xstar, ?_, fun k => hxstar_nn k, hxstar_ker, ?_⟩
      · intro j
        show (0:ℝ) ≤ _
        rw [hyA]
        by_cases hj : P j
        · have := hfL' _ (hcolL j hj); linarith
        · have := hfS _ (hcolS j hj); linarith
      · intro j
        rw [hyA]
        by_cases hj : P j
        · have := hfL' _ (hcolL j hj); have := hxstar_pos j hj; linarith
        · have := hfS _ (hcolS j hj); have := hxstar_nn j; linarith
