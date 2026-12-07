-- Prove2me | solution 1 for StengelZeroSum.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:29:00.681891+00:00
-- url     : https://prove2.me/submissions/bb7366be-6f4b-4ea1-b44a-70bebc23340b

import Mathlib
import Definitions.hex_a4.hex_97.Def_VanderbeiLP_StrictComp_PrimalDualPair

open Matrix VanderbeiLP.StrictComp

namespace StengelZeroSum.Supplement

/-- **Theorem 1 (LP duality)**, von Stengel, *Zero-Sum Games and Linear Programming Duality*, arXiv:2205.11196v6, Theorem 1, p.5:
"If the primal LP (1) and the dual LP (2) are feasible, then there exist feasible `x` and `y`
with `c⊤x = y⊤b`, which are therefore optimal solutions."

The primal LP (1) is `maximize c⊤x subject to Ax ≤ b, x ≥ 0` (p.4), the dual LP (2) is
`minimize y⊤b subject to y⊤A ≥ c⊤, y ≥ 0` (p.5).

**Formalization Note** (1) and (2) are the published `PrimalFeasible`/`DualFeasible`/
`PrimalOptimal`/`DualOptimal` of `VanderbeiLP.StrictComp` (same LP pair). `y⊤b` is
`b ⬝ᵥ y`. `0 < m`, `0 < n` are the paper's standing assumption (p.4). -/
theorem theorem_1_p2o_stage3 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hP : ∃ x : Fin n → ℝ, PrimalFeasible A b x) (hD : ∃ y : Fin m → ℝ, DualFeasible A c y) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ), PrimalFeasible A b x ∧ DualFeasible A c y ∧
      c ⬝ᵥ x = b ⬝ᵥ y ∧ PrimalOptimal A b c x ∧ DualOptimal A b c y := by
        classical
        have FM : ∀ (k : ℕ) (J : Type) [Fintype J] (a : J → Fin k → ℝ) (d : J → ℝ),
            (∀ z : Fin k → ℝ, ∃ j, d j < ∑ i, a j i * z i) →
            ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ i, ∑ j, u j * a j i = 0) ∧ ∑ j, u j * d j < 0 := by
          intro k
          induction k with
          | zero =>
            intro J _ a d h
            obtain ⟨j, hj⟩ := h (fun i => i.elim0)
            refine ⟨fun j' => if j' = j then 1 else 0, fun j' => by dsimp only; split_ifs <;> norm_num,
              fun i => i.elim0, ?_⟩
            simp only [Finset.univ_eq_empty, Finset.sum_empty] at hj
            simpa using hj
          | succ k ih =>
            intro J _ a d h
            let α : J → ℝ := fun j => a j 0
            let β : J → Fin k → ℝ := fun j i => a j i.succ
            let ω : J ⊕ (J × J) → J → ℝ := Sum.elim
              (fun j i => if i = j then (if α j = 0 then 1 else 0) else 0)
              (fun pq i => (if i = pq.1 then (if 0 < α pq.1 ∧ α pq.2 < 0 then -α pq.2 else 0) else 0)
                + (if i = pq.2 then (if 0 < α pq.1 ∧ α pq.2 < 0 then α pq.1 else 0) else 0))
            have hω0 : ∀ j' j, 0 ≤ ω j' j := by
              intro j' j
              rcases j' with j' | ⟨p, q⟩
              · simp only [ω, Sum.elim_inl]; split_ifs <;> norm_num
              · simp only [ω, Sum.elim_inr]
                apply add_nonneg <;> split_ifs with h1 h2 <;> first | linarith [h2.1, h2.2] | norm_num
            have hωs : ∀ j' (f : J → ℝ), ∑ j, ω j' j * f j = Sum.elim
                (fun j => (if α j = 0 then 1 else 0) * f j)
                (fun pq => (if 0 < α pq.1 ∧ α pq.2 < 0 then -α pq.2 else 0) * f pq.1 +
                  (if 0 < α pq.1 ∧ α pq.2 < 0 then α pq.1 else 0) * f pq.2) j' := by
              intro j' f
              rcases j' with j' | ⟨p, q⟩
              · simp [ω]
              · simp [ω, add_mul, Finset.sum_add_distrib]
            have hωα : ∀ j', ∑ j, ω j' j * α j = 0 := by
              intro j'
              rw [hωs]
              rcases j' with j' | ⟨p, q⟩
              · simp only [Sum.elim_inl]; split_ifs with h <;> simp [h]
              · simp only [Sum.elim_inr]; split_ifs with h <;> ring
            have hinf' : ∀ z' : Fin k → ℝ, ∃ j', (∑ j, ω j' j * d j) < ∑ i, (∑ j, ω j' j * β j i) * z' i := by
              intro z'
              by_contra hz
              push_neg at hz
              let s : J → ℝ := fun j => d j - ∑ i, β j i * z' i
              have hs : ∀ j', 0 ≤ ∑ j, ω j' j * s j := by
                intro j'
                have h0 := hz j'
                have e : ∑ i, (∑ j, ω j' j * β j i) * z' i = ∑ j, ω j' j * ∑ i, β j i * z' i := by
                  simp only [Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
                simp only [s, mul_sub, Finset.sum_sub_distrib]
                linarith
              have h1 : ∀ j, α j = 0 → 0 ≤ s j := by
                intro j hj
                have := hs (Sum.inl j)
                rw [hωs] at this
                simpa [hj] using this
              have h2 : ∀ p q, 0 < α p → α q < 0 → 0 ≤ -α q * s p + α p * s q := by
                intro p q hp hq
                have := hs (Sum.inr (p, q))
                rw [hωs] at this
                simpa [hp, hq] using this
              obtain ⟨t, ht⟩ : ∃ t, ∀ j, α j * t ≤ s j := by
                let L : Set ℝ := {r | ∃ q, α q < 0 ∧ r = s q / α q}
                let U : Set ℝ := {r | ∃ p, 0 < α p ∧ r = s p / α p}
                have hLf : L.Finite := (Set.finite_range (fun q => s q / α q)).subset
                  (by rintro r ⟨q, -, rfl⟩; exact ⟨q, rfl⟩)
                have hUf : U.Finite := (Set.finite_range (fun q => s q / α q)).subset
                  (by rintro r ⟨q, -, rfl⟩; exact ⟨q, rfl⟩)
                have hLU : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
                  rintro l ⟨q, hq, rfl⟩ u ⟨p, hp, rfl⟩
                  have e1 : s q / α q * α q = s q := div_mul_cancel₀ _ hq.ne
                  have e2 : s p / α p * α p = s p := div_mul_cancel₀ _ hp.ne'
                  have h22 := h2 p q hp hq
                  rw [← e1, ← e2] at h22
                  by_contra hlt
                  push_neg at hlt
                  nlinarith [mul_pos (mul_pos hp (neg_pos.2 hq)) (sub_pos.2 hlt)]
                refine ⟨if L.Nonempty then sSup L else sInf U, fun j => ?_⟩
                rcases lt_trichotomy (α j) 0 with hj | hj | hj
                · have hmem : s j / α j ∈ L := ⟨j, hj, rfl⟩
                  have hle : s j / α j ≤ (if L.Nonempty then sSup L else sInf U) := by
                    rw [if_pos ⟨_, hmem⟩]; exact le_csSup hLf.bddAbove hmem
                  rw [div_le_iff_of_neg hj] at hle
                  linarith
                · rw [hj, zero_mul]; exact h1 j hj
                · have hmem : s j / α j ∈ U := ⟨j, hj, rfl⟩
                  have hle : (if L.Nonempty then sSup L else sInf U) ≤ s j / α j := by
                    split_ifs with hne
                    · exact csSup_le hne (fun l hl => hLU l hl _ hmem)
                    · exact csInf_le hUf.bddBelow hmem
                  rw [le_div_iff₀ hj] at hle
                  linarith
              obtain ⟨j, hj⟩ := h (Fin.cons t z')
              rw [Fin.sum_univ_succ] at hj
              simp only [Fin.cons_zero, Fin.cons_succ] at hj
              have := ht j
              simp only [s, α, β] at this
              linarith
            obtain ⟨u', hu'0, hu'1, hu'2⟩ := ih (J ⊕ (J × J)) (fun j' i => ∑ j, ω j' j * β j i)
              (fun j' => ∑ j, ω j' j * d j) hinf'
            have swap : ∀ f : J → ℝ, ∑ j, (∑ j', u' j' * ω j' j) * f j
                = ∑ j', u' j' * ∑ j, ω j' j * f j := by
              intro f
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
            refine ⟨fun j => ∑ j', u' j' * ω j' j, ?_, ?_, ?_⟩
            · intro j; exact Finset.sum_nonneg (fun j' _ => mul_nonneg (hu'0 j') (hω0 j' j))
            · intro i
              refine Fin.cases ?_ (fun i => ?_) i
              · rw [swap (fun j => a j 0)]
                have := fun j' => hωα j'
                simp only [α] at this
                simp [this]
              · have := hu'1 i
                rw [swap (fun j => a j i.succ)]
                exact this
            · rw [swap d]; exact hu'2
        have FM' : ∀ (ι : Type) [Fintype ι] (J : Type) [Fintype J] (a : J → ι → ℝ) (d : J → ℝ),
            (∀ z : ι → ℝ, ∃ j, d j < ∑ i, a j i * z i) →
            ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ i, ∑ j, u j * a j i = 0) ∧ ∑ j, u j * d j < 0 := by
          intro ι _ J _ a d h
          let e := Fintype.equivFin ι
          obtain ⟨u, hu0, hu1, hu2⟩ := FM (Fintype.card ι) J (fun j i' => a j (e.symm i')) d (by
            intro z'
            obtain ⟨j, hj⟩ := h (fun i => z' (e i))
            refine ⟨j, ?_⟩
            have : ∑ i, a j i * z' (e i) = ∑ i', a j (e.symm i') * z' i' :=
              Fintype.sum_equiv e _ _ (fun i => by simp)
            linarith)
          exact ⟨u, hu0, fun i => by simpa using hu1 (e i), hu2⟩
        have hswap : ∀ (r : Fin n → ℝ) (s : Fin m → ℝ),
            ∑ j, r j * ∑ i, s i * A i j = ∑ i, s i * ∑ j, r j * A i j := by
          intro r s
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
        have pf : ∀ x, PrimalFeasible A b x ↔ (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, x j * A i j ≤ b i := by
          intro x
          have e : ∀ i, ∑ j, x j * A i j = ∑ j, A i j * x j :=
            fun i => Finset.sum_congr rfl (fun j _ => mul_comm _ _)
          simp only [PrimalFeasible, primalSlack, Pi.sub_apply, sub_nonneg, Matrix.mulVec, dotProduct, e]
        have df : ∀ y, DualFeasible A c y ↔ (∀ i, 0 ≤ y i) ∧ ∀ j, c j ≤ ∑ i, y i * A i j := by
          intro y
          have e : ∀ j, ∑ i, y i * A i j = ∑ i, A i j * y i :=
            fun j => Finset.sum_congr rfl (fun i _ => mul_comm _ _)
          simp only [DualFeasible, dualSlack, Pi.sub_apply, sub_nonneg, Matrix.mulVec, dotProduct, e,
            Matrix.transpose_apply]
        have hweak : ∀ x y, PrimalFeasible A b x → DualFeasible A c y → c ⬝ᵥ x ≤ b ⬝ᵥ y := by
          intro x y hx hy
          rw [pf] at hx; rw [df] at hy
          simp only [dotProduct]
          calc ∑ j, c j * x j ≤ ∑ j, x j * ∑ i, y i * A i j :=
                Finset.sum_le_sum (fun j _ => by
                  rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hy.2 j) (hx.1 j))
            _ = ∑ i, y i * ∑ j, x j * A i j := hswap x y
            _ ≤ ∑ i, b i * y i := Finset.sum_le_sum (fun i _ => by
                  rw [mul_comm (b i)]; exact mul_le_mul_of_nonneg_left (hx.2 i) (hy.1 i))
        have main : ∃ x y, PrimalFeasible A b x ∧ DualFeasible A c y ∧ b ⬝ᵥ y ≤ c ⬝ᵥ x := by
          by_contra hcon
          obtain ⟨x0, hx0⟩ := hP
          obtain ⟨y0, hy0⟩ := hD
          rw [pf] at hx0; rw [df] at hy0
          let a : (Fin m ⊕ (Fin n ⊕ (Fin n ⊕ (Fin m ⊕ Unit)))) → (Fin n ⊕ Fin m) → ℝ :=
            Sum.elim (fun i => Sum.elim (fun j => A i j) (fun _ => 0))
             (Sum.elim (fun j => Sum.elim (fun j' => if j' = j then -1 else 0) (fun _ => 0))
              (Sum.elim (fun j => Sum.elim (fun _ => 0) (fun i => -A i j))
               (Sum.elim (fun i => Sum.elim (fun _ => 0) (fun i' => if i' = i then -1 else 0))
                (fun _ => Sum.elim (fun j => -c j) (fun i => b i)))))
          let d : (Fin m ⊕ (Fin n ⊕ (Fin n ⊕ (Fin m ⊕ Unit)))) → ℝ :=
            Sum.elim (fun i => b i) (Sum.elim (fun _ => 0) (Sum.elim (fun j => -c j)
              (Sum.elim (fun _ => 0) (fun _ => 0))))
          obtain ⟨u, hu0, hu1, hu2⟩ := FM' _ _ a d (by
            intro z
            by_contra hz
            push_neg at hz
            apply hcon
            refine ⟨fun j => z (Sum.inl j), fun i => z (Sum.inr i), ?_, ?_, ?_⟩
            · rw [pf]
              refine ⟨fun j => ?_, fun i => ?_⟩
              · have := hz (Sum.inr (Sum.inl j))
                simp [a, d, Fintype.sum_sum_type] at this
                linarith
              · have := hz (Sum.inl i)
                simp [a, d, Fintype.sum_sum_type] at this
                simpa only [mul_comm] using this
            · rw [df]
              refine ⟨fun i => ?_, fun j => ?_⟩
              · have := hz (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
                simp [a, d, Fintype.sum_sum_type] at this
                linarith
              · have := hz (Sum.inr (Sum.inr (Sum.inl j)))
                simp [a, d, Fintype.sum_sum_type] at this
                simpa only [mul_comm] using this
            · have := hz (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
              simp [a, d, Fintype.sum_sum_type] at this
              simp only [dotProduct]
              linarith)
          have E1 : ∀ j, ∑ i, u (Sum.inl i) * A i j
              = u (Sum.inr (Sum.inl j)) + u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) * c j := by
            intro j
            have := hu1 (Sum.inl j)
            simp [a, Fintype.sum_sum_type] at this
            linarith
          have E2 : ∀ i, ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * A i j
              = u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) * b i
                - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) := by
            intro i
            have := hu1 (Sum.inr i)
            simp [a, Fintype.sum_sum_type] at this
            linarith
          have E3 : ∑ i, u (Sum.inl i) * b i < ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * c j := by
            simp [d, Fintype.sum_sum_type] at hu2
            linarith
          have hl0 : 0 ≤ u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := hu0 _
          rcases hl0.eq_or_lt with hl | hl
          · have H1 : 0 ≤ ∑ i, u (Sum.inl i) * b i := calc
                (0:ℝ) ≤ ∑ j, x0 j * ∑ i, u (Sum.inl i) * A i j :=
                  Finset.sum_nonneg (fun j _ => mul_nonneg (hx0.1 j) (by
                    rw [E1 j, ← hl]; simpa using hu0 (Sum.inr (Sum.inl j))))
                _ = ∑ i, u (Sum.inl i) * ∑ j, x0 j * A i j := hswap _ _
                _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx0.2 i) (hu0 _))
            have H2 : ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * c j ≤ 0 := calc
                ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * c j
                    ≤ ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * ∑ i, y0 i * A i j :=
                  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hy0.2 j) (hu0 _))
                _ = ∑ i, y0 i * ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * A i j := hswap _ _
                _ ≤ 0 := Finset.sum_nonpos (fun i _ => by
                  rw [E2 i, ← hl]
                  nlinarith [hy0.1 i, hu0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))])
            linarith
          · have H : u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
                  ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * c j ≤
                u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) * ∑ i, u (Sum.inl i) * b i := calc
                u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
                    ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * c j
                    = ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) *
                        (u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) * c j) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
                _ ≤ ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * ∑ i, u (Sum.inl i) * A i j :=
                  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (by
                    rw [E1 j]; linarith [hu0 (Sum.inr (Sum.inl j))]) (hu0 _))
                _ = ∑ i, u (Sum.inl i) * ∑ j, u (Sum.inr (Sum.inr (Sum.inl j))) * A i j := hswap _ _
                _ ≤ ∑ i, u (Sum.inl i) * (u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) * b i) :=
                  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by
                    rw [E2 i]; linarith [hu0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))]) (hu0 _))
                _ = _ := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
            have := mul_lt_mul_of_pos_left E3 hl
            linarith
        obtain ⟨x, y, hx, hy, hle⟩ := main
        have hge := hweak x y hx hy
        have heq : c ⬝ᵥ x = b ⬝ᵥ y := le_antisymm hge hle
        exact ⟨x, y, hx, hy, heq, ⟨hx, fun x' hx' => (hweak x' y hx' hy).trans heq.ge⟩,
          ⟨hy, fun y' hy' => heq.symm.le.trans (hweak x y' hx hy')⟩⟩

end StengelZeroSum.Supplement

theorem solution : type_of% @StengelZeroSum.Supplement.theorem_1_p2o_stage3 := @StengelZeroSum.Supplement.theorem_1_p2o_stage3
