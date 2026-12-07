-- Prove2me | solution 1 for RelaxedIndexability.Supplement.lemma_ec_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:20:47.749091+00:00
-- url     : https://prove2.me/submissions/b2d60726-3e33-401a-ad25-c75b2863da72

import Mathlib
import Definitions.hex_8e.hex_d8.Def_RelaxedIndexability_Supplement_kStepReward

open Matrix

open RelaxedIndexability
open RelaxedIndexability.Supplement

/-- **Lemma EC.1** (Liu, arXiv:2107.11939v4, Lemma EC.1, pp.ec12–ec13). Let `P` be an irreducible
and aperiodic `3 × 3` transition matrix (§EC.7), `B` a reward vector and `ω` a belief.

1. If `P` has only real eigenvalues and 3 linearly independent eigenvectors, then
   `h(k) = a₁ b₁^k + a₂ b₂^k + c` with `|b₁|, |b₂| < 1`.
2. If `P` has only real eigenvalues and exactly 2 linearly independent eigenvectors, then
   `h(k) = a b^k + c k b^(k−1) + d` with `|b| < 1`.
3. If `P` has a pair of conjugate complex (non-real) eigenvalues, then
   `h(k) = a′ A^k sin(kθ + b′) + c′` with `A ∈ (0,1)`, `a′ ≥ 0`, `θ ∈ (0, 2π)`, `b′ ∈ [0, 2π)`.

One of the three hypotheses holds.

**Formalization Note.** Irreducible and aperiodic is the equivalent `Matrix.IsPrimitive` (some
power of `P` is entrywise positive, as on p.ec11). Eigenvalues are the complex roots of the
characteristic polynomial. The number of linearly independent eigenvectors is the dimension of the
real span of the real eigenvectors, which are all of them when the eigenvalues are real. A real
matrix with a non-real eigenvalue also has its conjugate as an eigenvalue. -/
theorem solution (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3)) (hprim : P.IsPrimitive)
    (B : Fin 3 → ℝ) (ω : Fin 3 → ℝ) (hω : ω ∈ stdSimplex ℝ (Fin 3)) :
    ((∀ z : ℂ, (P.map (fun x : ℝ => (x : ℂ))).charpoly.IsRoot z → z.im = 0) →
      Module.finrank ℝ (Submodule.span ℝ {v : Fin 3 → ℝ | ∃ μ : ℝ, P *ᵥ v = μ • v}) = 3 →
      ∃ a₁ b₁ a₂ b₂ c : ℝ, IsDiagonalizableForm (kStepReward P B ω) a₁ b₁ a₂ b₂ c) ∧
    ((∀ z : ℂ, (P.map (fun x : ℝ => (x : ℂ))).charpoly.IsRoot z → z.im = 0) →
      Module.finrank ℝ (Submodule.span ℝ {v : Fin 3 → ℝ | ∃ μ : ℝ, P *ᵥ v = μ • v}) = 2 →
      ∃ a b c d : ℝ, IsJordanForm (kStepReward P B ω) a b c d) ∧
    ((∃ z : ℂ, (P.map (fun x : ℝ => (x : ℂ))).charpoly.IsRoot z ∧ z.im ≠ 0) →
      ∃ a' A θ b' c' : ℝ, IsComplexForm (kStepReward P B ω) a' A θ b' c') ∧
    (((∀ z : ℂ, (P.map (fun x : ℝ => (x : ℂ))).charpoly.IsRoot z → z.im = 0) ∧
        (Module.finrank ℝ (Submodule.span ℝ {v : Fin 3 → ℝ | ∃ μ : ℝ, P *ᵥ v = μ • v}) = 3 ∨
          Module.finrank ℝ (Submodule.span ℝ {v : Fin 3 → ℝ | ∃ μ : ℝ, P *ᵥ v = μ • v}) = 2)) ∨
      ∃ z : ℂ, (P.map (fun x : ℝ => (x : ℂ))).charpoly.IsRoot z ∧ z.im ≠ 0) := by
        classical
        set h := kStepReward P B ω with hhdef
        set Pc := P.map (fun x : ℝ => (x : ℂ)) with hPc
        set p := P 0 0 + P 1 1 + P 2 2 - 1 with hp
        set q := P.det with hq
        have hχ : P.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X^2 - Polynomial.C p * Polynomial.X + Polynomial.C q) := by
          have hrow : ∀ i, P i 2 = 1 - P i 0 - P i 1 := by
            intro i
            have := Matrix.sum_row_of_mem_rowStochastic hP i
            simp [Fin.sum_univ_three] at this
            linarith
          rw [hp, hq, Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
          simp only [charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ (by decide : (0:Fin 3) ≠ 1),
            Matrix.charmatrix_apply_ne _ _ _ (by decide : (0:Fin 3) ≠ 2), Matrix.charmatrix_apply_ne _ _ _ (by decide : (1:Fin 3) ≠ 0),
            Matrix.charmatrix_apply_ne _ _ _ (by decide : (1:Fin 3) ≠ 2), Matrix.charmatrix_apply_ne _ _ _ (by decide : (2:Fin 3) ≠ 0),
            Matrix.charmatrix_apply_ne _ _ _ (by decide : (2:Fin 3) ≠ 1)]
          rw [hrow 0, hrow 1, hrow 2]
          simp only [map_sub, map_add, map_mul, map_one]
          ring
        have hroot : ∀ z : ℂ, Pc.charpoly.IsRoot z ↔ (z - 1) * (z^2 - p*z + q) = 0 := by
          intro z
          have : Pc.charpoly = P.charpoly.map Complex.ofRealHom := Matrix.charpoly_map P Complex.ofRealHom
          rw [this, hχ, Polynomial.IsRoot.def]; simp
        have hCH : P^3 - (1+p) • P^2 + (p+q) • P - q • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
          have h0 := Matrix.aeval_self_charpoly P
          have : P.charpoly = Polynomial.X^3 - Polynomial.C (1+p) * Polynomial.X^2 + Polynomial.C (p+q) * Polynomial.X - Polynomial.C q := by
            rw [hχ]; simp only [map_add, map_one]; ring
          rw [this] at h0
          simpa [Algebra.smul_def] using h0
        have hCHv : ∀ v, P *ᵥ (P *ᵥ (P *ᵥ v)) = (1+p) • (P *ᵥ (P *ᵥ v)) - (p+q) • (P *ᵥ v) + q • v := by
          intro v
          have := congrArg (· *ᵥ v) hCH
          simp only [sub_mulVec, add_mulVec, smul_mulVec, zero_mulVec, one_mulVec, pow_succ, pow_zero, one_mul, ← mulVec_mulVec] at this
          rw [← sub_eq_zero, ← this]; abel
        set hv : ℕ → (Fin 3 → ℝ) → ℝ := fun k v => (ω ᵥ* P^k) ⬝ᵥ v with hvdef
        have hvB : ∀ k, h k = hv k B := fun k => rfl
        have hvs : ∀ k v, hv (k+1) v = hv k (P *ᵥ v) := by
          intro k v; simp only [hvdef]; rw [pow_succ, ← vecMul_vecMul, dotProduct_mulVec]
        have hvlin : ∀ k (a b : ℝ) v w, hv k (a • v + b • w) = a * hv k v + b * hv k w := by
          intro k a b v w; simp only [hvdef, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hvsub : ∀ k v w, hv k (v - w) = hv k v - hv k w := by
          intro k v w; simp only [hvdef, dotProduct_sub]
        have hvadd : ∀ k v w, hv k (v + w) = hv k v + hv k w := by
          intro k v w; simp only [hvdef, dotProduct_add]
        have hvsmul : ∀ k (a : ℝ) v, hv k (a • v) = a * hv k v := by
          intro k a v; simp only [hvdef, dotProduct_smul, smul_eq_mul]
        have hrec3 : ∀ k, h (k+3) = (1+p) * h (k+2) - (p+q) * h (k+1) + q * h k := by
          intro k
          simp only [hvB, hvs, hCHv, hvadd, hvsub, hvsmul]
        have hrec2 : ∀ l : ℝ, (∀ v, P *ᵥ (P *ᵥ v) = (1+l) • (P *ᵥ v) - l • v) →
            ∀ k, h (k+2) = (1+l) * h (k+1) - l * h k := by
          intro l hl k
          simp only [hvB, hvs, hl, hvsub, hvsmul]
        set s0 := h 2 - p * h 1 + q * h 0 with hs0
        have hs : ∀ k, h (k+2) - p * h (k+1) + q * h k = s0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [← ih, hrec3]; ring_nf
        -- boundedness lemma
        have hB : ∀ Y : Matrix (Fin 3) (Fin 3) ℝ, P * ((P - 1) * Y) = (P - 1) * Y → (P - 1) * Y = 0 := by
          intro Y hY
          set N := (P - 1) * Y with hN
          have hk : ∀ k : ℕ, P^k * Y = Y + (k:ℝ) • N := by
            intro k; induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', mul_assoc, ih, mul_add, mul_smul_comm, hY]
              have : P * Y = Y + N := by rw [hN, sub_mul, one_mul]; abel
              rw [this]; push_cast; rw [add_smul, one_smul]; abel
          ext i j
          simp only [Matrix.zero_apply]
          by_contra hne
          set C0 := ∑ l, |Y l j| + |Y i j| with hC0
          obtain ⟨k, hkC⟩ := exists_nat_gt (C0 / |N i j|)
          have hbd : |(P^k * Y) i j| ≤ ∑ l, |Y l j| := by
            have hst : P^k ∈ Matrix.rowStochastic ℝ (Fin 3) := pow_mem hP k
            rw [Matrix.mul_apply]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
            rw [abs_mul, abs_of_nonneg (hst.1 i l)]
            exact mul_le_of_le_one_left (abs_nonneg _) (Matrix.le_one_of_mem_rowStochastic hst)
          have := congrFun (congrFun (hk k) i) j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
          have hNpos : 0 < |N i j| := abs_pos.mpr hne
          have h1 : (k:ℝ) * |N i j| ≤ C0 := by
            have : |(k:ℝ) * N i j| ≤ |(P^k * Y) i j| + |Y i j| := by
              rw [this]; calc |(k:ℝ) * N i j| = |Y i j + (k:ℝ) * N i j - Y i j| := by ring_nf
                _ ≤ |Y i j + (k:ℝ) * N i j| + |Y i j| := abs_sub _ _
            rw [abs_mul, Nat.abs_cast] at this; linarith
          rw [div_lt_iff₀ hNpos] at hkC; linarith
        have E1 : ∀ z : ℂ, Pc.charpoly.IsRoot z → z ≠ 1 → ‖z‖ < 1 := by
          intro z hz hz1
          have hdet : (Matrix.scalar (Fin 3) z - Pc).det = 0 := by rw [← Matrix.eval_charpoly]; exact hz
          obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
          have hPv : Pc *ᵥ v = z • v := by
            rw [sub_mulVec, sub_eq_zero] at hv; rw [← hv]
            ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
          obtain ⟨m, hm, hpos⟩ := hprim.exists_pos_pow
          have hAst : P^m ∈ Matrix.rowStochastic ℝ (Fin 3) := pow_mem hP m
          have hpow : ∀ n : ℕ, Pc^n *ᵥ v = z^n • v := by
            intro n; induction n with
            | zero => simp
            | succ n ih => rw [pow_succ, ← mulVec_mulVec, hPv, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
          have hmap : (P^m).map (fun x : ℝ => (x:ℂ)) = Pc^m := by
            rw [hPc]; exact map_pow (Complex.ofRealHom.mapMatrix) P m
          have hAv : ∀ i, ∑ j, ((P^m) i j : ℂ) * v j = z^m * v i := by
            intro i
            have := congrFun (hpow m) i
            rw [← hmap] at this
            simpa [Matrix.mulVec, dotProduct] using this
          obtain ⟨i, hi⟩ : ∃ i, ∀ j, ‖v j‖ ≤ ‖v i‖ := Finite.exists_max (fun j => ‖v j‖)
          set M := ‖v i‖ with hMdef
          have hM : 0 < M := by
            rcases (norm_nonneg (v i)).lt_or_eq with h | h
            · exact h
            · exfalso; apply hv0; ext j; have := hi j; rw [hMdef, ← h] at this
              simpa using norm_le_zero_iff.mp this
          have hA0 : ∀ i j, 0 ≤ (P^m) i j := fun i j => hAst.1 i j
          have hrow : ∀ i, ∑ j, (P^m) i j = 1 := fun i => Matrix.sum_row_of_mem_rowStochastic hAst i
          have hle : ‖z^m * v i‖ ≤ ∑ j, (P^m) i j * ‖v j‖ := by
            rw [← hAv i]
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA0 i j)]
          have hle2 : ∑ j, (P^m) i j * ‖v j‖ ≤ M := by
            calc ∑ j, (P^m) i j * ‖v j‖ ≤ ∑ j, (P^m) i j * M :=
                  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hi j) (hA0 i j))
              _ = M := by rw [← Finset.sum_mul, hrow i, one_mul]
          have hzm : ‖z‖^m ≤ 1 := by
            have : ‖z‖^m * M ≤ 1 * M := by
              rw [one_mul]; have := hle.trans hle2; rwa [norm_mul, norm_pow] at this
            exact le_of_mul_le_mul_right this hM
          have hz1' : ‖z‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hzm
          rcases hz1'.lt_or_eq with hlt | heq
          · exact hlt
          exfalso
          set u := z^m * v i with hu
          have hnu : ‖u‖ = M := by rw [hu, norm_mul, norm_pow, heq, one_pow, one_mul]
          have hall : ∀ j, ‖v j‖ = M := by
            have hs : ∑ j, (P^m) i j * (M - ‖v j‖) = 0 := by
              apply le_antisymm
              · have : ∑ j, (P^m) i j * (M - ‖v j‖) = M - ∑ j, (P^m) i j * ‖v j‖ := by
                  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow i, one_mul]
                rw [this]; have := hle; rw [hnu] at this; linarith
              · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hA0 i j) (by linarith [hi j]))
            intro j
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hA0 i j) (by linarith [hi j]))).mp hs j (Finset.mem_univ j)
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h (hpos i j).ne'
            · linarith
          have hconst : ∀ j, v j = u := by
            have key : ∀ j, Complex.normSq (v j - u) = 2 * M^2 - 2 * (v j * (starRingEnd ℂ) u).re := by
              intro j
              rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hall j, hnu]; ring
            have hsumre : ∑ j, (P^m) i j * (v j * (starRingEnd ℂ) u).re = M^2 := by
              have : (u * (starRingEnd ℂ) u).re = M^2 := by
                rw [Complex.mul_conj, ← hnu, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
              rw [← this, hu, ← hAv i, Finset.sum_mul, Complex.re_sum]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [mul_assoc, Complex.re_ofReal_mul]
            have hs : ∑ j, (P^m) i j * Complex.normSq (v j - u) = 0 := by
              simp only [key, mul_sub, Finset.sum_sub_distrib]
              rw [← Finset.sum_mul, hrow i]
              have : ∑ j, (P^m) i j * (2 * (v j * (starRingEnd ℂ) u).re) = 2 * M^2 := by
                rw [← hsumre, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
              rw [this]; ring
            intro j
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hA0 i j) (Complex.normSq_nonneg _))).mp hs j (Finset.mem_univ j)
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h (hpos i j).ne'
            · exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h)
          have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hnu; linarith
          have := congrFun hPv 0
          simp only [Matrix.mulVec, dotProduct, hconst, Pi.smul_apply, smul_eq_mul] at this
          rw [← Finset.sum_mul] at this
          have hr0 : ∑ j, Pc 0 j = 1 := by
            rw [hPc]; simp only [Matrix.map_apply]; rw [← Complex.ofReal_sum, Matrix.sum_row_of_mem_rowStochastic hP 0]; simp
          rw [hr0, one_mul] at this
          apply hz1
          have := mul_right_cancel₀ hu0 (this.symm.trans (one_mul u).symm)
          exact this
        have U2 : ∀ (f g : ℕ → ℝ) (α β : ℝ), (∀ k, f (k+2) = α * f (k+1) + β * f k) →
            (∀ k, g (k+2) = α * g (k+1) + β * g k) → f 0 = g 0 → f 1 = g 1 → ∀ k, f k = g k := by
          intro f g α β hf hg h0 h1
          have : ∀ k, f k = g k ∧ f (k+1) = g (k+1) := by
            intro k; induction k with
            | zero => exact ⟨h0, h1⟩
            | succ k ih => exact ⟨ih.2, by rw [hf, hg, ih.1, ih.2]⟩
          exact fun k => (this k).1
        have F1 : ∀ (a b : ℝ) (f : ℕ → ℝ), a ≠ b → (∀ k, f (k+2) = (a+b) * f (k+1) - a*b * f k) →
            ∃ c1 c2 : ℝ, ∀ k, f k = c1 * a^k + c2 * b^k := by
          intro a b f hab hf
          have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
          refine ⟨(f 1 - b * f 0)/(a-b), (a * f 0 - f 1)/(a-b), ?_⟩
          apply U2 f _ (a+b) (-(a*b))
          · intro k; rw [hf]; ring
          · intro k; ring
          · field_simp; ring
          · field_simp; ring
        have F2 : ∀ (a : ℝ) (f : ℕ → ℝ), (∀ k, f (k+2) = (a+a) * f (k+1) - a*a * f k) →
            ∃ c1 c2 : ℝ, ∀ k, f k = c1 * a^k + c2 * (k:ℝ) * a^(k-1) := by
          intro a f hf
          refine ⟨f 0, f 1 - a * f 0, ?_⟩
          apply U2 f _ (a+a) (-(a*a))
          · intro k; rw [hf]; ring
          · intro k; rcases k with _ | k
            · simp; ring
            · simp only [Nat.add_sub_cancel, show k + 1 + 2 - 1 = k + 2 by omega, show k + 1 + 1 - 1 = k + 1 by omega]
              push_cast; ring
          · simp
          · simp; ring
        set E := {v : Fin 3 → ℝ | ∃ μ : ℝ, P *ᵥ v = μ • v} with hE
        set W := Submodule.span ℝ E with hW
        have hfin3 : W = ⊤ → Module.finrank ℝ W = 3 := by
          intro h; rw [h, finrank_top]; simp
        have htop : Module.finrank ℝ W = 3 → W = ⊤ := by
          intro h; apply Submodule.eq_top_of_finrank_eq; rw [h]; simp
        have S2 : ∀ a b : ℝ, a ≠ b → (∀ v, P *ᵥ (P *ᵥ v) = (a+b) • (P *ᵥ v) - (a*b) • v) → W = ⊤ := by
          intro a b hab hv
          rw [eq_top_iff]; intro v _
          have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
          have e1 : P *ᵥ v - b • v ∈ W := Submodule.subset_span ⟨a, by
            rw [mulVec_sub, mulVec_smul, hv]; ext i; simp; ring⟩
          have e2 : P *ᵥ v - a • v ∈ W := Submodule.subset_span ⟨b, by
            rw [mulVec_sub, mulVec_smul, hv]; ext i; simp; ring⟩
          have : v = (1/(a-b)) • (P *ᵥ v - b • v) - (1/(a-b)) • (P *ᵥ v - a • v) := by
            ext i; simp; field_simp; ring
          rw [this]; exact W.sub_mem (W.smul_mem _ e1) (W.smul_mem _ e2)
        have S3 : ∀ a b c : ℝ, a ≠ b → a ≠ c → b ≠ c →
            (∀ v, P *ᵥ (P *ᵥ (P *ᵥ v)) = (a+b+c) • (P *ᵥ (P *ᵥ v)) - (a*b+b*c+c*a) • (P *ᵥ v) + (a*b*c) • v) → W = ⊤ := by
          intro a b c hab hac hbc hv
          rw [eq_top_iff]; intro v _
          have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
          have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
          have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
          have key : ∀ x y z : ℝ, x + y + z = a + b + c → x*(y+z) + y*z = a*b+b*c+c*a → x*y*z = a*b*c →
              P *ᵥ (P *ᵥ v) - (y+z) • (P *ᵥ v) + (y*z) • v ∈ W := by
            intro x y z h1 h2 h3
            refine Submodule.subset_span ⟨x, ?_⟩
            rw [mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, hv v]; ext i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination (-(P *ᵥ (P *ᵥ v)) i) * h1 + ((P *ᵥ v) i) * h2 - (v i) * h3
          have ka := key a b c rfl (by ring) (by ring)
          have kb := key b a c (by ring) (by ring) (by ring)
          have kc := key c a b (by ring) (by ring) (by ring)
          have : v = (1/((a-b)*(a-c))) • (P *ᵥ (P *ᵥ v) - (b+c) • (P *ᵥ v) + (b*c) • v)
              + (1/((b-a)*(b-c))) • (P *ᵥ (P *ᵥ v) - (a+c) • (P *ᵥ v) + (a*c) • v)
              + (1/((c-a)*(c-b))) • (P *ᵥ (P *ᵥ v) - (a+b) • (P *ᵥ v) + (a*b) • v) := by
            have hba' : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
            have hca' : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
            have hcb' : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbc)
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            field_simp; ring
          rw [this]; exact W.add_mem (W.add_mem (W.smul_mem _ ka) (W.smul_mem _ kb)) (W.smul_mem _ kc)
        have hge2 : ∀ w : Fin 3 → ℝ, w ≠ 0 → ∀ l : ℝ, l ≠ 1 → P *ᵥ w = l • w → 2 ≤ Module.finrank ℝ W := by
          intro w hw0 l hl hw
          have h1 : P *ᵥ (1 : Fin 3 → ℝ) = (1:ℝ) • 1 := by rw [one_smul]; exact hP.2
          have hli : LinearIndependent ℝ ![(1 : Fin 3 → ℝ), w] := by
            rw [LinearIndependent.pair_iff]
            intro s t hst
            have h2 := congrArg (P *ᵥ ·) hst
            simp only [mulVec_add, mulVec_smul, h1, hw, one_smul, mulVec_zero] at h2
            have h3 : (t * (l - 1)) • w = 0 := by
              ext i; have e1 := congrFun hst i; have e2 := congrFun h2 i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.one_apply] at e1 e2 ⊢
              linear_combination e2 - e1
            have ht : t = 0 := by
              rcases smul_eq_zero.mp h3 with h | h
              · rcases mul_eq_zero.mp h with h | h
                · exact h
                · exact absurd (sub_eq_zero.mp h) hl
              · exact absurd h hw0
            refine ⟨?_, ht⟩
            have e1 := congrFun hst 0
            simp [ht] at e1
            exact e1
          have hsub : Submodule.span ℝ (Set.range ![(1 : Fin 3 → ℝ), w]) ≤ W := by
            apply Submodule.span_mono
            rintro _ ⟨i, rfl⟩
            fin_cases i
            · exact ⟨1, h1⟩
            · exact ⟨l, hw⟩
          have := Submodule.finrank_mono hsub
          rw [finrank_span_eq_card hli] at this
          simpa using this
        have F3 : ∀ (p q : ℝ) (f : ℕ → ℝ), p^2 < 4*q → q < 1 → (∀ k, f (k+2) = p * f (k+1) - q * f k) →
            ∃ a' A θ b' : ℝ, 0 ≤ a' ∧ A ∈ Set.Ioo 0 1 ∧ θ ∈ Set.Ioo 0 (2 * Real.pi) ∧
              b' ∈ Set.Ico 0 (2 * Real.pi) ∧ ∀ k : ℕ, f k = a' * A ^ k * Real.sin ((k : ℝ) * θ + b') := by
          intro p q f hpq hq1 hf
          have hq0 : 0 < q := by nlinarith [sq_nonneg p]
          set r := Real.sqrt q with hr
          have hr0 : 0 < r := Real.sqrt_pos.mpr hq0
          have hrq : r^2 = q := Real.sq_sqrt hq0.le
          have hr1 : r < 1 := by rw [hr, Real.sqrt_lt' one_pos]; simpa using hq1
          set x := p / (2 * r) with hx
          have hx2 : x^2 < 1 := by
            rw [hx, div_pow, mul_pow, hrq, div_lt_one (by positivity)]; linarith
          have hxl : -1 < x := by nlinarith
          have hxu : x < 1 := by nlinarith
          set θ := Real.arccos x with hθ
          have hcos : Real.cos θ = x := Real.cos_arccos hxl.le hxu.le
          have hsin : 0 < Real.sin θ := by
            rw [hθ, Real.sin_arccos]; apply Real.sqrt_pos.mpr; nlinarith
          have hθ0 : 0 < θ := Real.arccos_pos.mpr hxu
          have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hxl
          have hp : p = 2 * r * Real.cos θ := by rw [hcos, hx]; field_simp
          set α := f 0
          set β := (f 1 / r - α * Real.cos θ) / Real.sin θ with hβ
          have hfg : ∀ k : ℕ, f k = r^k * (α * Real.cos (k * θ) + β * Real.sin (k * θ)) := by
            apply U2 f _ p (-q)
            · intro k; rw [hf]; ring
            · intro k
              have e1 : ((k+2 : ℕ) : ℝ) * θ = ((k+1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
              have e2 : ((k : ℕ) : ℝ) * θ = ((k+1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
              rw [e1, e2, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub, hp, ← hrq]
              ring
            · simp [α]
            · simp only [pow_one, Nat.cast_one, one_mul]
              rw [hβ]; field_simp; ring
          set zc : ℂ := ⟨β, α⟩ with hzc
          set φ := Complex.arg zc with hφ
          have hRc : ‖zc‖ * Real.cos φ = β := Complex.norm_mul_cos_arg zc
          have hRs : ‖zc‖ * Real.sin φ = α := Complex.norm_mul_sin_arg zc
          have hφ1 : -Real.pi < φ := Complex.neg_pi_lt_arg zc
          have hφ2 : φ ≤ Real.pi := Complex.arg_le_pi zc
          refine ⟨‖zc‖, r, θ, if φ < 0 then φ + 2 * Real.pi else φ, norm_nonneg _, ⟨hr0, hr1⟩,
            ⟨hθ0, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
          · split_ifs with h
            · constructor <;> linarith
            · constructor <;> linarith [Real.pi_pos]
          · intro k
            have hs : Real.sin ((k:ℝ) * θ + (if φ < 0 then φ + 2 * Real.pi else φ)) = Real.sin ((k:ℝ) * θ + φ) := by
              split_ifs
              · rw [← add_assoc, Real.sin_add_two_pi]
              · rfl
            rw [hs, Real.sin_add, hfg k, ← hRc, ← hRs]; ring
        by_cases hD : p^2 < 4*q
        · -- complex case
          set sd := Real.sqrt (4*q - p^2) with hsd
          have hsd2 : sd^2 = 4*q - p^2 := Real.sq_sqrt (by linarith)
          have hsd0 : 0 < sd := Real.sqrt_pos.mpr (by linarith)
          set zc : ℂ := ⟨p/2, sd/2⟩ with hzc
          have hzroot : Pc.charpoly.IsRoot zc := by
            rw [hroot]; apply mul_eq_zero_of_right
            apply Complex.ext
            · simp [hzc, pow_two]; linear_combination (-1/4 : ℝ) * hsd2
            · simp [hzc, pow_two]; ring
          have hzim : zc.im ≠ 0 := by simp [hzc]; exact hsd0.ne'
          have hnotall : ¬ (∀ z : ℂ, Pc.charpoly.IsRoot z → z.im = 0) := fun H => hzim (H zc hzroot)
          have hq1 : q < 1 := by
            have hz1 : zc ≠ 1 := by intro h1; apply hzim; rw [h1]; simp
            have := E1 zc hzroot hz1
            have hn : ‖zc‖^2 = q := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; linear_combination (1/4 : ℝ) * hsd2
            nlinarith [norm_nonneg zc]
          refine ⟨fun H => absurd H hnotall, fun H => absurd H hnotall, ?_, Or.inr ⟨zc, hzroot, hzim⟩⟩
          intro _
          have hQ1 : 1 - p + q ≠ 0 := by nlinarith [sq_nonneg (2 - p)]
          set c' := s0 / (1 - p + q) with hc'
          have hc'' : c' * (1 - p + q) = s0 := div_mul_cancel₀ _ hQ1
          have hfrec : ∀ k, (h (k+2) - c') = p * (h (k+1) - c') - q * (h k - c') := by
            intro k; linear_combination (hs k) - hc''
          obtain ⟨a', A, θ, b', ha, hA, hθ, hb, hk⟩ := F3 p q (fun k => h k - c') (by linarith) hq1 hfrec
          exact ⟨a', A, θ, b', c', ha, hA, hθ, hb, fun k => eq_add_of_sub_eq (hk k)⟩
        · -- real case
          push Not at hD
          set sd := Real.sqrt (p^2 - 4*q) with hsd
          have hsd2 : sd^2 = p^2 - 4*q := Real.sq_sqrt (by linarith)
          set l2 := (p + sd)/2 with hl2
          set l3 := (p - sd)/2 with hl3
          have hpl : p = l2 + l3 := by rw [hl2, hl3]; ring
          have hql : q = l2 * l3 := by rw [hl2, hl3]; linear_combination hsd2/4
          have hroot' : ∀ z : ℂ, Pc.charpoly.IsRoot z ↔ (z - 1) * ((z - l2) * (z - l3)) = 0 := by
            intro z; rw [hroot]
            have : (z^2 - (p:ℂ)*z + q) = (z - l2)*(z - l3) := by rw [hpl, hql]; push_cast; ring
            rw [this]
          have hallreal : ∀ z : ℂ, Pc.charpoly.IsRoot z → z.im = 0 := by
            intro z hz; rw [hroot'] at hz
            rcases mul_eq_zero.mp hz with h1 | h1
            · rw [sub_eq_zero.mp h1]; simp
            rcases mul_eq_zero.mp h1 with h1 | h1
            · rw [sub_eq_zero.mp h1]; simp
            · rw [sub_eq_zero.mp h1]; simp
          have hnotC : ¬ ∃ z : ℂ, Pc.charpoly.IsRoot z ∧ z.im ≠ 0 := by
            rintro ⟨z, hz, hz'⟩; exact hz' (hallreal z hz)
          have habs : ∀ l : ℝ, (l = l2 ∨ l = l3) → l ≠ 1 → |l| < 1 := by
            intro l hl hl1
            have hr : Pc.charpoly.IsRoot (l:ℂ) := by
              rw [hroot']; rcases hl with rfl | rfl <;> simp
            have hne : (l:ℂ) ≠ 1 := by exact_mod_cast hl1
            have := E1 (l:ℂ) hr hne
            rwa [Complex.norm_real, Real.norm_eq_abs] at this
          have hCHv' : ∀ v, P *ᵥ (P *ᵥ (P *ᵥ v)) = (1 + l2 + l3) • (P *ᵥ (P *ᵥ v))
              - (1*l2 + l2*l3 + l3*1) • (P *ᵥ v) + (1*l2*l3) • v := by
            intro v
            have e1 : (1 + p) = 1 + l2 + l3 := by rw [hpl]; ring
            have e2 : (p + q) = 1*l2 + l2*l3 + l3*1 := by rw [hpl, hql]; ring
            have e3 : q = 1*l2*l3 := by rw [hql]; ring
            rw [hCHv v, e1, e2, e3]
          have hfinle : Module.finrank ℝ W ≤ 3 := by
            have := Submodule.finrank_le W; simpa using this
          suffices key : (Module.finrank ℝ W = 3 → ∃ a₁ b₁ a₂ b₂ c : ℝ, IsDiagonalizableForm h a₁ b₁ a₂ b₂ c) ∧
              (Module.finrank ℝ W = 2 → ∃ a b c d : ℝ, IsJordanForm h a b c d) ∧
              (Module.finrank ℝ W = 3 ∨ Module.finrank ℝ W = 2) by
            exact ⟨fun _ => key.1, fun _ => key.2.1, fun H => absurd H hnotC, Or.inl ⟨hallreal, key.2.2⟩⟩
          by_cases hb : l2 = 1 ∨ l3 = 1
          · -- case (b): 1 is a double root
            set l := p - 1 with hl
            have hq' : q = p - 1 := by
              rcases hb with hb | hb
              · rw [hql, hpl, hb]; ring
              · rw [hql, hpl, hb]; ring
            have hlroot : l = l2 ∨ l = l3 := by
              rcases hb with hb | hb
              · right; rw [hl, hpl, hb]; ring
              · left; rw [hl, hpl, hb]; ring
            have hmat : P * ((P - 1) * (P - l • 1)) = (P - 1) * (P - l • 1) := by
              rw [← sub_eq_zero, ← hCH]
              simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_succ, pow_zero, mul_assoc]
              rw [hq', hl]; module
            have hN0 := hB _ hmat
            have hNv : ∀ v, P *ᵥ (P *ᵥ v) = (1 + l) • (P *ᵥ v) - (1 * l) • v := by
              intro v
              have := congrArg (· *ᵥ v) hN0
              simp only [sub_mul, mul_sub, mul_one, one_mul, mul_smul_comm, sub_mulVec, smul_mulVec, one_mulVec,
                zero_mulVec, ← mulVec_mulVec] at this
              rw [← sub_eq_zero, ← this]; module
            by_cases hl1 : l = 1
            · -- P = 1
              have hmat1 : P * ((P - 1) * 1) = (P - 1) * 1 := by
                rw [hl1, one_smul] at hN0
                rw [mul_one, ← sub_eq_zero]
                have : P * (P - 1) - (P - 1) = (P - 1) * (P - 1) := by noncomm_ring
                rw [this, hN0]
              have hP1 : P = 1 := by have := hB 1 hmat1; rw [mul_one, sub_eq_zero] at this; exact this
              have hconst : ∀ k, h k = h 0 := by
                intro k; simp only [hhdef, kStepReward, hP1, one_pow]
              have htop' : W = ⊤ := S2 1 0 one_ne_zero (fun v => by rw [hP1]; simp)
              refine ⟨fun _ => ⟨0, 0, 0, 0, h 0, by simp, by simp, fun k => by rw [hconst k]; ring⟩,
                fun _ => ⟨0, 0, 0, h 0, by simp, fun k => by rw [hconst k]; ring⟩, Or.inl (hfin3 htop')⟩
            · have hlabs := habs l hlroot hl1
              have hr2 := hrec2 l (fun v => by rw [hNv v, one_mul])
              obtain ⟨c1, c2, hc⟩ := F1 1 l h (Ne.symm hl1) (fun k => by rw [hr2 k]; ring)
              have htop' : W = ⊤ := S2 1 l (Ne.symm hl1) hNv
              refine ⟨fun _ => ⟨c2, l, 0, 0, c1, hlabs, by simp, fun k => by rw [hc k]; ring⟩,
                fun _ => ⟨c2, l, 0, c1, hlabs, fun k => by rw [hc k]; ring⟩, Or.inl (hfin3 htop')⟩
          · -- case (a)
            push Not at hb
            obtain ⟨h21, h31⟩ := hb
            have ha2 := habs l2 (Or.inl rfl) h21
            have ha3 := habs l3 (Or.inr rfl) h31
            have hQ1 : 1 - p + q ≠ 0 := by
              rw [hpl, hql]
              have : 1 - (l2 + l3) + l2 * l3 = (1 - l2) * (1 - l3) := by ring
              rw [this]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h21)) (sub_ne_zero.mpr (Ne.symm h31))
            set c' := s0 / (1 - p + q) with hc'
            have hc'' : c' * (1 - p + q) = s0 := div_mul_cancel₀ _ hQ1
            have hfrec : ∀ k, (h (k+2) - c') = (l2 + l3) * (h (k+1) - c') - l2 * l3 * (h k - c') := by
              intro k; rw [← hpl, ← hql]; linear_combination (hs k) - hc''
            by_cases h23 : l2 = l3
            · -- (a2) double root l ≠ 1
              obtain ⟨c1, c2, hc⟩ := F2 l2 (fun k => h k - c') (fun k => by rw [hfrec k, h23])
              have hJ : ∃ a b c d : ℝ, IsJordanForm h a b c d :=
                ⟨c1, l2, c2, c', ha2, fun k => eq_add_of_sub_eq (hc k)⟩
              have hCHl : ∀ v, P *ᵥ (P *ᵥ (P *ᵥ v)) = (1 + l2 + l2) • (P *ᵥ (P *ᵥ v))
                  - (1*l2 + l2*l2 + l2*1) • (P *ᵥ v) + (1*l2*l2) • v := by
                intro v; have := hCHv' v; rw [← h23] at this; exact this
              refine ⟨fun hfr => ?_, fun _ => hJ, ?_⟩
              · have hWt := htop hfr
                let L := Matrix.mulVecLin P
                let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := L ∘ₗ L - (1 + l2) • L + l2 • LinearMap.id
                have hT : ∀ v, T v = P *ᵥ (P *ᵥ v) - (1 + l2) • (P *ᵥ v) + l2 • v := by
                  intro v; simp [T, L]
                have hker : W ≤ LinearMap.ker T := by
                  rw [hW]; apply Submodule.span_le.mpr
                  rintro w ⟨μ, hμ⟩
                  show T w = 0
                  have e3 : ∀ i, ((μ - 1) * (μ - l2)^2) * w i = 0 := by
                    intro i; have := congrFun (hCHl w) i
                    simp only [hμ, mulVec_smul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at this
                    linear_combination this
                  rw [hT]; ext i
                  simp only [hμ, mulVec_smul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
                  have : (μ - 1) * (μ - l2) * w i = 0 := by
                    by_cases hμl : μ = l2
                    · simp [hμl]
                    · have hne : μ - l2 ≠ 0 := sub_ne_zero.mpr hμl
                      have h' : ((μ - 1) * (μ - l2) * w i) * (μ - l2) = 0 := by linear_combination e3 i
                      exact (mul_eq_zero.mp h').resolve_right hne
                  linear_combination this
                have hall : ∀ v, P *ᵥ (P *ᵥ v) = (1 + l2) • (P *ᵥ v) - l2 • v := by
                  intro v
                  have hv : v ∈ W := by rw [hWt]; trivial
                  have := hker hv
                  rw [LinearMap.mem_ker, hT] at this
                  rw [← sub_eq_zero, ← this]; module
                have hr2 := hrec2 l2 hall
                obtain ⟨d1, d2, hd⟩ := F1 1 l2 h (Ne.symm h21) (fun k => by rw [hr2 k]; ring)
                exact ⟨d2, l2, 0, 0, d1, ha2, by simp, fun k => by rw [hd k]; ring⟩
              · by_cases hNz : ∀ v, P *ᵥ (P *ᵥ v) = (1 + l2) • (P *ᵥ v) - (1 * l2) • v
                · exact Or.inl (hfin3 (S2 1 l2 (Ne.symm h21) hNz))
                · push Not at hNz
                  obtain ⟨w, hw⟩ := hNz
                  set u := P *ᵥ (P *ᵥ w) - (1 + l2) • (P *ᵥ w) + (1 * l2) • w with hu
                  have hu0 : u ≠ 0 := by
                    intro h0; apply hw; rw [← sub_eq_zero, ← h0, hu]; module
                  have hPu : P *ᵥ u = l2 • u := by
                    rw [hu, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, hCHl w]
                    module
                  have := hge2 u hu0 l2 h21 hPu
                  omega
            · -- (a1) distinct
              obtain ⟨c1, c2, hc⟩ := F1 l2 l3 (fun k => h k - c') h23 hfrec
              have htop' : W = ⊤ := S3 1 l2 l3 (Ne.symm h21) (Ne.symm h31) h23 hCHv'
              have h3 := hfin3 htop'
              refine ⟨fun _ => ⟨c1, l2, c2, l3, c', ha2, ha3, fun k => eq_add_of_sub_eq (hc k)⟩,
                fun h2 => by omega, Or.inl h3⟩
