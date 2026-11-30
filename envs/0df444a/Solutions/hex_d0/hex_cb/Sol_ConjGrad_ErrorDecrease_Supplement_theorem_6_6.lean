-- Prove2me | solution 1 for ConjGrad.ErrorDecrease.Supplement.theorem_6_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:03.790549+00:00
-- url     : https://prove2.me/submissions/4dc3e9cb-43af-4066-80f2-3e283448ae10

import Mathlib
import Definitions.hex_eb.hex_c9.Def_ConjGrad_ErrorDecrease_cgIter
import Definitions.hex_d9.hex_72.Def_ConjGrad_ErrorDecrease_errorFun

open Matrix

open ConjGrad
open ConjGrad.ErrorDecrease

/-- Theorem 6:6 (Hestenes–Stiefel 1952, p. 417): the projection of `xⱼ` on the line through `x₀`
and `xₘ = h` is `x₀ + sⱼ(h − x₀)` with `sⱼ = (xⱼ − x₀, h − x₀)/|h − x₀|²`, and
`0 = s₀ < s₁ < ⋯ < s_{m−1} < sₘ = 1`; `m` is the step at which the cg-method terminates. -/
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (k x₀ h : Fin n → ℝ) (hh : A *ᵥ h = k) (m : ℕ) (hm : (cgIter A k x₀ m).r = 0)
    (hact : ∀ j < m, (cgIter A k x₀ j).r ≠ 0) :
    (∀ j : ℕ, ((cgIter A k x₀ j).x - (x₀ + (((cgIter A k x₀ j).x - x₀) ⬝ᵥ (h - x₀) /
        ((h - x₀) ⬝ᵥ (h - x₀))) • (h - x₀))) ⬝ᵥ (h - x₀) = 0) ∧
    ((cgIter A k x₀ 0).x - x₀) ⬝ᵥ (h - x₀) / ((h - x₀) ⬝ᵥ (h - x₀)) = 0 ∧
    (0 < m → ((cgIter A k x₀ m).x - x₀) ⬝ᵥ (h - x₀) / ((h - x₀) ⬝ᵥ (h - x₀)) = 1) ∧
    (∀ j : ℕ, j < m →
      ((cgIter A k x₀ j).x - x₀) ⬝ᵥ (h - x₀) / ((h - x₀) ⬝ᵥ (h - x₀)) <
        ((cgIter A k x₀ (j + 1)).x - x₀) ⬝ᵥ (h - x₀) / ((h - x₀) ⬝ᵥ (h - x₀))) := by
          have hsym : ∀ u v : Fin n → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
            intro u v
            have hT : Aᵀ = A := by
              have := hA.1
              rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
          have hpos : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (A *ᵥ w) := by
            intro w hw
            simpa using hA.dotProduct_mulVec_pos hw
          have hnn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
            intro w
            by_cases hw : w = 0
            · simp [hw]
            · exact (hpos w hw).le
          have hself : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ w := fun w =>
            Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))
          have hzero : ∀ w : Fin n → ℝ, w ⬝ᵥ w = 0 → w = 0 := fun w hw => dotProduct_self_eq_zero.mp hw
          suffices key : ∀ (X R P : ℕ → (Fin n → ℝ)) (α β : ℕ → ℝ),
              X 0 = x₀ → R 0 = k - A *ᵥ X 0 → P 0 = R 0 →
              (∀ i, α i = R i ⬝ᵥ R i / (P i ⬝ᵥ (A *ᵥ P i))) →
              (∀ i, β i = R (i+1) ⬝ᵥ R (i+1) / (R i ⬝ᵥ R i)) →
              (∀ i, X (i+1) = X i + α i • P i) →
              (∀ i, R (i+1) = R i - α i • (A *ᵥ P i)) →
              (∀ i, P (i+1) = R (i+1) + β i • P i) →
              R m = 0 → (∀ j < m, R j ≠ 0) →
              (∀ j : ℕ, (X j - (x₀ + ((X j - x₀) ⬝ᵥ (h - x₀) /
                ((h - x₀) ⬝ᵥ (h - x₀))) • (h - x₀))) ⬝ᵥ (h - x₀) = 0) ∧
              (X 0 - x₀) ⬝ᵥ (h - x₀) / ((h - x₀) ⬝ᵥ (h - x₀)) = 0 ∧
              (0 < m → (X m - x₀) ⬝ᵥ (h - x₀) / ((h - x₀) ⬝ᵥ (h - x₀)) = 1) ∧
              (∀ j : ℕ, j < m →
                (X j - x₀) ⬝ᵥ (h - x₀) / ((h - x₀) ⬝ᵥ (h - x₀)) <
                  (X (j + 1) - x₀) ⬝ᵥ (h - x₀) / ((h - x₀) ⬝ᵥ (h - x₀))) by
            exact key (fun i => (cgIter A k x₀ i).x) (fun i => (cgIter A k x₀ i).r)
              (fun i => (cgIter A k x₀ i).p) (fun i => cgAlpha A (cgIter A k x₀ i))
              (fun i => (cgIter A k x₀ (i+1)).r ⬝ᵥ (cgIter A k x₀ (i+1)).r /
                ((cgIter A k x₀ i).r ⬝ᵥ (cgIter A k x₀ i).r))
              rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              hm hact
          intro X R P α β hX0 hR0 hP0 hα hβ hX hRs hPs hRm hact'
          have hα0 : ∀ i, 0 ≤ α i := fun i => by rw [hα]; exact div_nonneg (hself _) (hnn _)
          have hβ0 : ∀ i, 0 ≤ β i := fun i => by rw [hβ]; exact div_nonneg (hself _) (hself _)
          have hRX : ∀ i, R i = k - A *ᵥ X i := by
            intro i
            induction i with
            | zero => exact hR0
            | succ i ih =>
              rw [hRs, hX, ih, Matrix.mulVec_add, Matrix.mulVec_smul]; abel
          have hRP0 : ∀ i, R i = 0 → P i = 0 := by
            intro i hi
            cases i with
            | zero => rw [hP0, hi]
            | succ i => rw [hPs, hβ, hi]; simp
          have hαP : ∀ i, α i = 0 → P i = 0 := by
            intro i hi
            rw [hα, div_eq_zero_iff] at hi
            rcases hi with hi | hi
            · exact hRP0 i (hzero _ hi)
            · by_contra hne
              exact (hpos _ hne).ne' hi
          have hQ : ∀ i, (∀ j < i, R i ⬝ᵥ P j = 0 ∧ R i ⬝ᵥ R j = 0 ∧ P i ⬝ᵥ (A *ᵥ P j) = 0) ∧
              R i ⬝ᵥ P i = R i ⬝ᵥ R i := by
            intro i
            induction i with
            | zero => exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by rw [hP0]⟩
            | succ i ih =>
              obtain ⟨ih1, ih2⟩ := ih
              have hii : R (i+1) ⬝ᵥ P i = 0 := by
                by_cases hp : P i = 0
                · rw [hp]; simp
                · have hpp := hpos _ hp
                  rw [hRs, sub_dotProduct, smul_dotProduct, dotProduct_comm (A *ᵥ P i), ih2, hα]
                  simp only [smul_eq_mul]
                  field_simp
                  ring
              have ha : ∀ j < i + 1, R (i+1) ⬝ᵥ P j = 0 := by
                intro j hj
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
                · rw [hRs, sub_dotProduct, smul_dotProduct, dotProduct_comm (A *ᵥ P i), ← hsym,
                    (ih1 j hj).1, (ih1 j hj).2.2]
                  simp
                · rw [hj]; exact hii
              have hb : ∀ j < i + 1, R (i+1) ⬝ᵥ R j = 0 := by
                intro j hj
                cases j with
                | zero => rw [← hP0]; exact ha 0 hj
                | succ j =>
                  have e : R (j+1) = P (j+1) - β j • P j := by rw [hPs]; abel
                  rw [e, dotProduct_sub, dotProduct_smul, ha _ hj, ha j (by omega)]
                  simp
              have hRA : ∀ j < i + 1, R (i+1) ⬝ᵥ (A *ᵥ P j) = 0 → True := fun _ _ _ => trivial
              have hRA' : ∀ j < i, R (i+1) ⬝ᵥ (A *ᵥ P j) = 0 := by
                intro j hj
                by_cases h0 : α j = 0
                · rw [hαP j h0]; simp
                · have e : α j • (A *ᵥ P j) = R j - R (j+1) := by rw [hRs]; abel
                  have : α j * (R (i+1) ⬝ᵥ (A *ᵥ P j)) = 0 := by
                    rw [← smul_eq_mul, ← dotProduct_smul, e, dotProduct_sub, hb j (by omega),
                      hb (j+1) (by omega)]
                    simp
                  rcases mul_eq_zero.mp this with h1 | h1
                  · exact absurd h1 h0
                  · exact h1
              refine ⟨fun j hj => ⟨ha j hj, hb j hj, ?_⟩, ?_⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
                · rw [hPs, add_dotProduct, smul_dotProduct, hRA' j hj, (ih1 j hj).2.2]; simp
                · subst hj
                  by_cases h0 : α j = 0
                  · rw [hαP j h0]; simp
                  · have e : α j • (A *ᵥ P j) = R j - R (j+1) := by rw [hRs]; abel
                    have h1 : α j * (R (j+1) ⬝ᵥ (A *ᵥ P j)) = - (R (j+1) ⬝ᵥ R (j+1)) := by
                      rw [← smul_eq_mul, ← dotProduct_smul, e, dotProduct_sub, hb j (by omega)]
                      simp
                    have hp : P j ≠ 0 := by
                      intro hp; apply h0; rw [hα, hp]; simp
                    have hpp := hpos _ hp
                    have hrr : R j ⬝ᵥ R j ≠ 0 := by
                      intro hr; apply h0; rw [hα, hr]; simp
                    rw [hPs, add_dotProduct, smul_dotProduct, hβ, smul_eq_mul]
                    rw [hα] at h1
                    field_simp at h1 ⊢
                    linear_combination h1
              · rw [hPs, dotProduct_add, dotProduct_smul, hii]; simp
          have hPP : ∀ l d, 0 ≤ P (l + d) ⬝ᵥ P l := by
            intro l d
            induction d with
            | zero => exact hself _
            | succ d ih =>
              rw [← add_assoc, hPs, add_dotProduct, smul_dotProduct, ((hQ (l+d+1)).1 l (by omega)).1,
                smul_eq_mul, zero_add]
              exact mul_nonneg (hβ0 _) ih
          have hEm : h - X m = 0 := by
            have e : A *ᵥ (h - X m) = 0 := by rw [Matrix.mulVec_sub, hh, ← hRX]; exact hRm
            by_contra hne
            have := hpos _ hne
            rw [e] at this; simp at this
          have hEP : ∀ d t, t + d = m → ∀ l ≤ t, 0 ≤ (h - X t) ⬝ᵥ P l := by
            intro d
            induction d with
            | zero => intro t ht l _; rw [show t = m by omega, hEm]; simp
            | succ d ih =>
              intro t ht l hl
              have e : h - X t = (h - X (t+1)) + α t • P t := by rw [hX]; abel
              rw [e, add_dotProduct, smul_dotProduct, smul_eq_mul]
              have h1 := ih (t+1) (by omega) l (by omega)
              have h2 := hPP l (t - l)
              rw [show l + (t - l) = t by omega] at h2
              have h3 := mul_nonneg (hα0 t) h2
              linarith
          have hdne : 0 < m → 0 < (h - x₀) ⬝ᵥ (h - x₀) := by
            intro hm0
            rcases (hself (h - x₀)).lt_or_eq with h1 | h1
            · exact h1
            · exfalso
              have e : h = x₀ := sub_eq_zero.mp (hzero _ h1.symm)
              apply hact' 0 hm0
              rw [hR0, hX0, ← e, hh, sub_self]
          have hαpos : ∀ j < m, 0 < α j ∧ 0 < P j ⬝ᵥ P j := by
            intro j hj
            have hr : 0 < R j ⬝ᵥ R j := by
              rcases (hself (R j)).lt_or_eq with h1 | h1
              · exact h1
              · exact absurd (hzero _ h1.symm) (hact' j hj)
            have hp : P j ≠ 0 := by
              intro hp
              have := (hQ j).2
              rw [hp] at this; simp at this; linarith
            refine ⟨?_, ?_⟩
            · rw [hα]; exact div_pos hr (hpos _ hp)
            · rcases (hself (P j)).lt_or_eq with h1 | h1
              · exact h1
              · exact absurd (hzero _ h1.symm) hp
          have hG : ∀ j < m, ∀ e t, t + e = j → α j * (P j ⬝ᵥ P j) ≤ (h - X t) ⬝ᵥ P j := by
            intro j hj e
            induction e with
            | zero =>
              intro t ht
              have ht' : t = j := by omega
              subst ht'
              have e1 : h - X t = (h - X (t+1)) + α t • P t := by rw [hX]; abel
              rw [e1, add_dotProduct, smul_dotProduct, smul_eq_mul]
              have h1 := hEP (m - (t+1)) (t+1) (by omega) t (by omega)
              linarith
            | succ e ih =>
              intro t ht
              have e1 : h - X t = (h - X (t+1)) + α t • P t := by rw [hX]; abel
              rw [e1, add_dotProduct, smul_dotProduct, smul_eq_mul]
              have h1 := ih (t+1) (by omega)
              have h2 := hPP t (j - t)
              rw [show t + (j - t) = j by omega, dotProduct_comm] at h2
              have h3 := mul_nonneg (hα0 t) h2
              linarith
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro j
            by_cases hd : (h - x₀) ⬝ᵥ (h - x₀) = 0
            · rw [hzero _ hd]; simp
            · rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hd,
                sub_dotProduct]
              ring
          · rw [hX0]; simp
          · intro hm0
            have e : X m - x₀ = h - x₀ := by
              have := hEm; rw [sub_eq_zero] at this; rw [← this]
            rw [e]; exact div_self (hdne hm0).ne'
          · intro j hj
            have hd := hdne (by omega)
            apply div_lt_div_of_pos_right _ hd
            have e : X (j+1) - x₀ = (X j - x₀) + α j • P j := by rw [hX]; abel
            rw [e, add_dotProduct, smul_dotProduct, smul_eq_mul]
            have h1 := hG j hj j 0 (by omega)
            rw [hX0] at h1
            have h2 := hαpos j hj
            have h3 : 0 < α j * (P j ⬝ᵥ P j) := mul_pos h2.1 h2.2
            have h4 : P j ⬝ᵥ (h - x₀) = (h - x₀) ⬝ᵥ P j := dotProduct_comm _ _
            nlinarith
