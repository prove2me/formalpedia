-- Prove2me | solution 1 for MinVolEllipsoid.Supplement.eq_29
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:12:35.362671+00:00
-- url     : https://prove2.me/submissions/c62e308d-c7db-4e59-aaa0-117ec565427c

import Mathlib
import Definitions.hex_84.hex_ea.Def_MinVolEllipsoid_Supplement_polytope
import Definitions.hex_e1.hex_4a.Def_MinVolEllipsoid_Supplement_logVolSmvie
import Definitions.hex_6d.hex_29.Def_MinVolEllipsoid_Supplement_dual29Value

open MinVolEllipsoid
open MinVolEllipsoid.Supplement

/-- **Display (29): strong duality for the scaled maximum volume inscribed ellipsoid problem**
(Mittal & Hanasusanto, arXiv:1807.07507v4, Appendix B.1, displays (28)–(29), p.31: "The Lagrange
dual of (28) is given by (29) … To show that strong duality holds, a Slater point can be constructed
… Therefore, the objective function of (29) is the logarithm of Vol(ℰ_smvie).").

Let `𝒫 = {x ∈ ℝᴷ : Sx ≤ t}` satisfy Assumption 1 (compact, convex, full-dimensional). Then the
optimal value of the dual

`inf Kρ⊤t − K − log det(−½(S⊤Λ + Λ⊤S))  s.t. Λ ∈ ℝ^{J×K}, ρ ∈ ℝᴶ, S⊤ρ = 0, ‖Λ_{j:}‖ ≤ ρ_j ∀ j`  (29)

equals the optimal value of (28), `sup { log det B : ‖B S_{j:}‖ + K S_{j:}⊤d ≤ K t_j ∀ j }`, which
is `log Vol(ℰ_smvie)`.

**Formalization Note** Both optimal values are `EReal`-valued (`dual29Value`, `logVolSmvie`), so the
equality is between genuine extended-real optimal values; the domains of `log det` are the positive
definite matrices. Assumption 1 is the paper's standing assumption (p.1) for (27)–(29), whose proof
of strong duality uses a point in the interior of `𝒫`. -/
theorem solution {n m : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ)
    (hPc : IsCompact (polytope S t)) (hPcv : Convex ℝ (polytope S t))
    (hPi : (interior (polytope S t)).Nonempty) :
    dual29Value S t = logVolSmvie S t := by
      set_option maxHeartbeats 4000000 in
      open Matrix in
      · classical
        have hCS : ∀ a b : Fin n → ℝ, a ⬝ᵥ b ≤ √(a ⬝ᵥ a) * √(b ⬝ᵥ b) := by
          intro a b
          have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
          simpa [dotProduct, sq] using this
        have hLD : ∀ B M : Matrix (Fin n) (Fin n) ℝ, B.PosDef → M.PosDef →
            Real.log B.det + Real.log M.det ≤ (B * M).trace - n := by
          intro B M hB hM
          obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin n) (Fin n) ℝ, M = Lᵀ * L := by
            open scoped MatrixOrder in
            obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
            exact ⟨L, by simpa [Matrix.star_eq_conjTranspose] using hL⟩
          have hX : (L * B * Lᵀ).PosSemidef := by
            simpa using hB.posSemidef.mul_mul_conjTranspose_same L
          have hdet : (L * B * Lᵀ).det = B.det * M.det := by
            rw [hL]; simp only [Matrix.det_mul, Matrix.det_transpose]; ring
          have htr : (L * B * Lᵀ).trace = (B * M).trace := by
            rw [hL, Matrix.trace_mul_comm (L * B), ← Matrix.mul_assoc, Matrix.trace_mul_comm]
          have hpos : 0 < B.det * M.det := mul_pos hB.det_pos hM.det_pos
          rw [← Real.log_mul hB.det_pos.ne' hM.det_pos.ne', ← hdet, ← htr]
          have hH := hX.isHermitian
          rw [hH.det_eq_prod_eigenvalues, hH.trace_eq_sum_eigenvalues] at *
          have hdet' := hdet
          simp only [RCLike.ofReal_real_eq_id, id] at hdet' ⊢
          have hle : ∏ i, hH.eigenvalues i ≤ Real.exp (∑ i, hH.eigenvalues i - n) := by
            rw [show (∑ i, hH.eigenvalues i - (n:ℝ)) = ∑ i, (hH.eigenvalues i - 1) by
              simp [Finset.sum_sub_distrib]]
            rw [Real.exp_sum]
            apply Finset.prod_le_prod (fun i _ => hX.eigenvalues_nonneg i)
            intro i _
            linarith [Real.add_one_le_exp (hH.eigenvalues i - 1)]
          have hprodpos : 0 < ∏ i, hH.eigenvalues i := by rw [hdet']; exact hpos
          calc Real.log (∏ i, hH.eigenvalues i) ≤ Real.log (Real.exp (∑ i, hH.eigenvalues i - n)) :=
                Real.log_le_log hprodpos hle
            _ = _ := Real.log_exp _
        have hTr : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (Λ : Matrix (Fin m) (Fin n) ℝ), Bᵀ = B →
            (B * (-((1 / 2 : ℝ) • (Sᵀ * Λ + Λᵀ * S)))).trace = -∑ j, Λ j ⬝ᵥ (B *ᵥ S j) := by
          intro B Λ hB
          have e1 : ∑ j, Λ j ⬝ᵥ (B *ᵥ S j) = (Λ * B * Sᵀ).trace := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
              Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
          have e2 : (B * (Sᵀ * Λ)).trace = (Λ * B * Sᵀ).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
          have e3 : (B * (Λᵀ * S)).trace = (Λ * B * Sᵀ).trace := by
            rw [← Matrix.trace_transpose]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB]
            rw [Matrix.trace_mul_comm]; exact e2
          rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, Matrix.mul_add,
            Matrix.trace_add, e2, e3, e1]
          simp; ring
        have hSd : ∀ (ρ : Fin m → ℝ) (d : Fin n → ℝ), Sᵀ *ᵥ ρ = 0 → ∑ j, ρ j * (S j ⬝ᵥ d) = 0 := by
          intro ρ d h
          have : (Sᵀ *ᵥ ρ) ⬝ᵥ d = ∑ j, ρ j * (S j ⬝ᵥ d) := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]; rfl
          rw [← this, h, zero_dotProduct]
        have hWeak : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), B.PosDef →
            (∀ j, √((B *ᵥ S j) ⬝ᵥ (B *ᵥ S j)) + (n : ℝ) * (S j ⬝ᵥ d) ≤ (n : ℝ) * t j) →
            ∀ (Λ : Matrix (Fin m) (Fin n) ℝ) (ρ : Fin m → ℝ), Sᵀ *ᵥ ρ = 0 →
            (∀ j, √(Λ j ⬝ᵥ Λ j) ≤ ρ j) → (-((1 / 2 : ℝ) • (Sᵀ * Λ + Λᵀ * S))).PosDef →
            Real.log B.det ≤ (n : ℝ) * (ρ ⬝ᵥ t) - n - Real.log (-((1 / 2 : ℝ) • (Sᵀ * Λ + Λᵀ * S))).det := by
          intro B d hB hf Λ ρ h1 h2 h3
          have hBs : Bᵀ = B := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
          have hρ : ∀ j, 0 ≤ ρ j := fun j => (Real.sqrt_nonneg _).trans (h2 j)
          have a1 : ∀ j, -(Λ j ⬝ᵥ (B *ᵥ S j)) ≤ ρ j * (n * t j - n * (S j ⬝ᵥ d)) := by
            intro j
            have := hCS (-Λ j) (B *ᵥ S j)
            simp only [neg_dotProduct, dotProduct_neg, neg_neg] at this
            calc -(Λ j ⬝ᵥ (B *ᵥ S j)) ≤ √(Λ j ⬝ᵥ Λ j) * √((B *ᵥ S j) ⬝ᵥ (B *ᵥ S j)) := this
              _ ≤ ρ j * √((B *ᵥ S j) ⬝ᵥ (B *ᵥ S j)) :=
                mul_le_mul_of_nonneg_right (h2 j) (Real.sqrt_nonneg _)
              _ ≤ ρ j * (n * t j - n * (S j ⬝ᵥ d)) :=
                mul_le_mul_of_nonneg_left (by linarith [hf j]) (hρ j)
          have a2 : ∑ j, ρ j * (n * t j - n * (S j ⬝ᵥ d)) = n * (ρ ⬝ᵥ t) := by
            have := hSd ρ d h1
            simp only [mul_sub, Finset.sum_sub_distrib, dotProduct, Finset.mul_sum] at this ⊢
            have e : ∑ x, ∑ i, ρ x * (↑n * (S x i * d i)) = n * ∑ j, ∑ i, ρ j * (S j i * d i) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [e, this, mul_zero, sub_zero]
            exact Finset.sum_congr rfl fun _ _ => by ring
          have key : (B * (-((1 / 2 : ℝ) • (Sᵀ * Λ + Λᵀ * S)))).trace ≤ n * (ρ ⬝ᵥ t) := by
            rw [hTr B Λ hBs, ← a2, ← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun j _ => a1 j
          have := hLD B _ hB h3
          linarith
        obtain ⟨B, d, hB, hf, hmax, Λ, ρ, h1, h2, h3, hobj⟩ : ∃ (B : Matrix (Fin n) (Fin n) ℝ)
            (d : Fin n → ℝ), B.PosDef ∧
            (∀ j, √((B *ᵥ S j) ⬝ᵥ (B *ᵥ S j)) + (n : ℝ) * (S j ⬝ᵥ d) ≤ (n : ℝ) * t j) ∧
            (∀ (B' : Matrix (Fin n) (Fin n) ℝ) (d' : Fin n → ℝ), B'.PosDef →
              (∀ j, √((B' *ᵥ S j) ⬝ᵥ (B' *ᵥ S j)) + (n : ℝ) * (S j ⬝ᵥ d') ≤ (n : ℝ) * t j) →
              B'.det ≤ B.det) ∧
            ∃ (Λ : Matrix (Fin m) (Fin n) ℝ) (ρ : Fin m → ℝ), Sᵀ *ᵥ ρ = 0 ∧
              (∀ j, √(Λ j ⬝ᵥ Λ j) ≤ ρ j) ∧ (-((1 / 2 : ℝ) • (Sᵀ * Λ + Λᵀ * S))).PosDef ∧
              (n : ℝ) * (ρ ⬝ᵥ t) - n - Real.log (-((1 / 2 : ℝ) • (Sᵀ * Λ + Λᵀ * S))).det
                = Real.log B.det := by
          rcases Nat.eq_zero_or_pos n with hn | hn
          · subst hn
            have hpd : ∀ X : Matrix (Fin 0) (Fin 0) ℝ, X.PosDef := fun X =>
              Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i; exact i.elim0)
                (fun x hx => (hx (Subsingleton.elim _ _)).elim)
            refine ⟨1, 0, hpd 1, fun j => by simp [dotProduct], fun B' d' _ _ => by simp,
              0, 0, by simp, fun j => by simp, hpd _, by simp⟩
          · have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
            have hdnn : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ v := fun v => by
              simpa using dotProduct_star_self_nonneg v
            have hdpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ v := fun v hv => by
              simpa using (dotProduct_star_self_pos_iff (v := v)).mpr hv
            obtain ⟨x0, δ, hδ, hx0⟩ : ∃ (x0 : Fin n → ℝ) (δ : ℝ), 0 < δ ∧
                ∀ j, S j ⬝ᵥ x0 + δ * √(S j ⬝ᵥ S j) ≤ t j := by
              obtain ⟨x0, hx0⟩ := hPi
              rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx0
              obtain ⟨ε, hε, hball⟩ := hx0
              refine ⟨x0, ε / 2, by positivity, fun j => ?_⟩
              have hmem : ∀ y : Fin n → ℝ, dist y x0 < ε → S j ⬝ᵥ y ≤ t j := fun y hy => hball hy j
              by_cases hS : S j = 0
              · have := hmem x0 (by simpa using hε)
                simpa [hS] using this
              · have hpos : 0 < S j ⬝ᵥ S j := hdpos _ hS
                set a := √(S j ⬝ᵥ S j) with ha
                have hapos : 0 < a := Real.sqrt_pos.mpr hpos
                have haa : a * a = S j ⬝ᵥ S j := Real.mul_self_sqrt hpos.le
                have hk : ∀ k, |S j k| ≤ a := fun k => Real.abs_le_sqrt (by
                  have := Finset.single_le_sum (f := fun l => S j l * S j l)
                    (fun l _ => mul_self_nonneg (S j l)) (Finset.mem_univ k)
                  simpa [dotProduct, sq] using this)
                have hy := hmem (x0 + (ε / 2 / a) • S j) (by
                  rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
                  have : ‖S j‖ ≤ a := (pi_norm_le_iff_of_nonneg hapos.le).mpr fun k => by
                    simpa [Real.norm_eq_abs] using hk k
                  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
                  calc ε / 2 / a * ‖S j‖ ≤ ε / 2 / a * a := by gcongr
                    _ = ε / 2 := by field_simp
                    _ < ε := by linarith)
                rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← haa] at hy
                have : ε / 2 / a * (a * a) = ε / 2 * a := by field_simp
                linarith
            set B0 : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) * δ) • (1 : Matrix (Fin n) (Fin n) ℝ) with hB0def
            have hB0pd : B0.PosDef := Matrix.PosDef.one.smul (by positivity)
            have hB0 : ∀ j, √((B0 *ᵥ S j) ⬝ᵥ (B0 *ᵥ S j)) + (n : ℝ) * (S j ⬝ᵥ x0) ≤ (n : ℝ) * t j := by
              intro j
              have e : (B0 *ᵥ S j) = ((n : ℝ) * δ) • S j := by
                simp [B0, Matrix.smul_mulVec]
              rw [e, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
                Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
              have := hx0 j
              have h := mul_le_mul_of_nonneg_left (hx0 j) hn'.le
              linarith
            clear_value B0
            obtain ⟨R, hR⟩ := hPc.isBounded.exists_norm_le
            set K : Set (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) := {p | p.1.PosSemidef ∧
              ∀ j, √((p.1 *ᵥ S j) ⬝ᵥ (p.1 *ᵥ S j)) + (n : ℝ) * (S j ⬝ᵥ p.2) ≤ (n : ℝ) * t j} with hK
            have hcin : ∀ p ∈ K, ∀ u : Fin n → ℝ, u ⬝ᵥ u ≤ 1 →
                p.2 + (1 / (n:ℝ)) • (p.1 *ᵥ u) ∈ polytope S t := by
              rintro ⟨X, y⟩ ⟨hX, hXc⟩ u hu
              have hXs : Xᵀ = X := by
                simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.isHermitian.eq
              simp only [polytope, Set.mem_setOf_eq, Pi.le_def]
              intro j
              show S j ⬝ᵥ (y + (1/(n:ℝ)) • (X *ᵥ u)) ≤ t j
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
              have e : S j ⬝ᵥ (X *ᵥ u) = (X *ᵥ S j) ⬝ᵥ u := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hXs]
              have h1 := hCS (X *ᵥ S j) u
              have h2 : √(u ⬝ᵥ u) ≤ 1 := Real.sqrt_le_one.mpr hu
              have h3 := hXc j
              have h4 : (X *ᵥ S j) ⬝ᵥ u ≤ √((X *ᵥ S j) ⬝ᵥ (X *ᵥ S j)) :=
                h1.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) h2)
              rw [e]
              have : 1 / (n:ℝ) * ((X *ᵥ S j) ⬝ᵥ u) ≤ t j - S j ⬝ᵥ y := by
                rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn']; simp only at h3; linarith
              linarith
            have hbound : ∀ p ∈ K, (∀ k l, |p.1 k l| ≤ 2 * n * R) ∧ (∀ k, |p.2 k| ≤ R) := by
              intro p hp
              have hd : ∀ k, |p.2 k| ≤ R := fun k => by
                have h0 := hR _ (by simpa using hcin p hp 0 (by simp))
                have h00 := norm_le_pi_norm p.2 k
                rw [Real.norm_eq_abs] at h00
                exact h00.trans h0
              refine ⟨fun k l => ?_, hd⟩
              have hu : (Pi.single l (1:ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single l 1 ≤ 1 := by simp
              have h1 := hR _ (hcin p hp _ hu)
              have h2 : |(p.2 + (1 / (n:ℝ)) • (p.1 *ᵥ Pi.single l 1)) k| ≤ R := by
                have h00 := norm_le_pi_norm (p.2 + (1 / (n:ℝ)) • (p.1 *ᵥ Pi.single l 1)) k
                rw [Real.norm_eq_abs] at h00
                exact h00.trans h1
              have h3 : (p.2 + (1 / (n:ℝ)) • (p.1 *ᵥ Pi.single l 1)) k = p.2 k + p.1 k l / n := by
                simp [Matrix.mulVec_single]; ring
              rw [h3] at h2
              have h4 := hd k
              have : |p.1 k l / n| ≤ 2 * R := by
                calc |p.1 k l / n| = |(p.2 k + p.1 k l / n) - p.2 k| := by ring_nf
                  _ ≤ |p.2 k + p.1 k l / n| + |p.2 k| := abs_sub _ _
                  _ ≤ 2 * R := by linarith
              rw [abs_div, abs_of_pos hn', div_le_iff₀ hn'] at this
              linarith
            have hKcl : IsClosed K := by
              rw [hK, Set.setOf_and]
              apply IsClosed.inter
              · have : {p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) | p.1.PosSemidef} =
                    {p | p.1ᴴ = p.1} ∩ ⋂ x : Fin n → ℝ, {p | 0 ≤ star x ⬝ᵥ (p.1 *ᵥ x)} := by
                  ext p; simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
                rw [this]
                exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
                  (isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))
              · simp only [Set.setOf_forall]
                exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
            have hbox : IsCompact ((Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
                Set.Icc (-(2*n*R)) (2*n*R)) ×ˢ (Set.univ.pi fun _ : Fin n => Set.Icc (-R) R) :
                Set (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))) :=
              (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
                (isCompact_univ_pi fun _ => isCompact_Icc)
            have hKc : IsCompact K := hbox.of_isClosed_subset hKcl (fun p hp =>
              ⟨fun k _ => fun l _ => abs_le.mp ((hbound p hp).1 k l),
                fun k _ => abs_le.mp ((hbound p hp).2 k)⟩)
            have hmem0 : (B0, x0) ∈ K := ⟨hB0pd.posSemidef, hB0⟩
            clear_value K
            obtain ⟨p, hpK, hpmax⟩ := hKc.exists_isMaxOn ⟨(B0, x0), hmem0⟩
              ((continuous_fst.matrix_det).continuousOn)
            have hdetp : B0.det ≤ p.1.det := isMaxOn_iff.mp hpmax (B0, x0) hmem0
            rw [hK] at hpK
            have hBpd : p.1.PosDef := (hpK.1.posDef_iff_det_ne_zero).mpr
              (ne_of_gt (lt_of_lt_of_le hB0pd.det_pos hdetp))
            refine ⟨p.1, p.2, hBpd, hpK.2, fun B' d' hB' hf' =>
              isMaxOn_iff.mp hpmax (B', d') (by rw [hK]; exact ⟨hB'.posSemidef, hf'⟩), ?_⟩
            obtain ⟨B, d⟩ := p
            simp only at hBpd hpK hdetp ⊢
            have hBs : Bᵀ = B := by
              simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hBpd.isHermitian.eq
            have hf := hpK.2
            have hmaxK : ∀ (B' : Matrix (Fin n) (Fin n) ℝ) (d' : Fin n → ℝ), B'.PosSemidef →
                (∀ j, √((B' *ᵥ S j) ⬝ᵥ (B' *ᵥ S j)) + (n:ℝ) * (S j ⬝ᵥ d') ≤ (n:ℝ) * t j) →
                B'.det ≤ B.det := fun B' d' h1 h2 =>
              isMaxOn_iff.mp hpmax (B', d') (by rw [hK]; exact ⟨h1, h2⟩)
            have hdetU : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBpd.isUnit
            have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetU
            have hBinv' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hdetU
            have hBiT : (B⁻¹)ᵀ = B⁻¹ := by rw [Matrix.transpose_nonsing_inv, hBs]
            have hBinj : ∀ v : Fin n → ℝ, v ≠ 0 → B *ᵥ v ≠ 0 := fun v hv h => by
              have := hBpd.dotProduct_mulVec_pos hv
              rw [h] at this; simp at this
            obtain ⟨A, hA⟩ : ∃ A : Finset (Fin m), A = Finset.univ.filter (fun j => S j ≠ 0 ∧
                √((B *ᵥ S j) ⬝ᵥ (B *ᵥ S j)) + (n:ℝ) * (S j ⬝ᵥ d) = (n:ℝ) * t j) := ⟨_, rfl⟩
            have hmemA : ∀ j, j ∈ A ↔ (S j ≠ 0 ∧
                √((B *ᵥ S j) ⬝ᵥ (B *ᵥ S j)) + (n:ℝ) * (S j ⬝ᵥ d) = (n:ℝ) * t j) := by
              intro j; rw [hA]; simp
            obtain ⟨a, ha⟩ : ∃ a : Fin m → ℝ, a = fun j => √((B *ᵥ S j) ⬝ᵥ (B *ᵥ S j)) := ⟨_, rfl⟩
            have haa : ∀ j, a j * a j = (B *ᵥ S j) ⬝ᵥ (B *ᵥ S j) := fun j => by
              rw [ha]; exact Real.mul_self_sqrt (hdnn _)
            have hapos : ∀ j ∈ A, 0 < a j := fun j hj => by
              rw [ha]; exact Real.sqrt_pos.mpr (hdpos _ (hBinj _ ((hmemA j).mp hj).1))
            have hfeqA : ∀ j ∈ A, a j + (n:ℝ) * (S j ⬝ᵥ d) = (n:ℝ) * t j := fun j hj => by
              rw [ha]; exact ((hmemA j).mp hj).2
            obtain ⟨c, hc⟩ : ∃ c : Fin m → ℝ, c = fun j => if j ∈ A then (a j)⁻¹ else 0 := ⟨_, rfl⟩
            obtain ⟨w, hw⟩ : ∃ w : Fin m → Fin n → ℝ, w = fun j => (a j)⁻¹ • (B *ᵥ S j) := ⟨_, rfl⟩
            obtain ⟨u, hu⟩ : ∃ u : Fin m → (Fin n → Fin n → ℝ) × (Fin n → ℝ), u = fun j =>
                (fun k l => c j * (S j k * w j l + w j k * S j l) / 2, fun k => c j * S j k) := ⟨_, rfl⟩
            obtain ⟨T, hT⟩ : ∃ T : (Fin n → Fin n → ℝ) × (Fin n → ℝ),
                T = (fun k l => B⁻¹ k l / n, 0) := ⟨_, rfl⟩
            obtain ⟨Fl, hFl⟩ : ∃ Fl : (Fin m → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) × (Fin n → ℝ),
                Fl = Fintype.linearCombination ℝ u := ⟨_, rfl⟩
            have hsum2 : ∀ (α β : ℝ) (x y : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ),
                ∑ k, ∑ l, (α * (x k * y l) + β * (y k * x l)) * G k l =
                  α * (x ⬝ᵥ (G *ᵥ y)) + β * (y ⬝ᵥ (G *ᵥ x)) := by
              intro α β x y G
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
            have htrace : ∀ X G : Matrix (Fin n) (Fin n) ℝ, ∑ k, ∑ l, X k l * G k l = (X * Gᵀ).trace := by
              intro X G; simp [Matrix.trace, Matrix.mul_apply]
            have hTC : T ∈ Fl '' stdSimplex ℝ (Fin m) := by
              by_contra hTC
              obtain ⟨f, s1, s2, hf1, hs12, hf2⟩ := geometric_hahn_banach_compact_closed
                ((convex_stdSimplex ℝ (Fin m)).linear_image Fl)
                ((isCompact_stdSimplex ℝ (Fin m)).image Fl.continuous_of_finiteDimensional)
                (convex_singleton T) isClosed_singleton (Set.disjoint_singleton_right.mpr hTC)
              have hfT : s1 < f T := hs12.trans (hf2 T rfl)
              have hfu : ∀ j, f (u j) < s1 := fun j => hf1 _ ⟨Pi.single j 1, single_mem_stdSimplex ℝ j,
                by rw [hFl, Fintype.linearCombination_apply]; simp [Pi.single_apply]⟩
              obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin n) (Fin n) ℝ,
                  H = Matrix.of fun k l => f (Pi.single k (Pi.single l 1), 0) := ⟨_, rfl⟩
              obtain ⟨h, hh⟩ : ∃ h : Fin n → ℝ, h = fun k => f (0, Pi.single k 1) := ⟨_, rfl⟩
              have hfrep : ∀ X y, f (X, y) = ∑ k, ∑ l, X k l * H k l + ∑ k, y k * h k := by
                intro X y
                have e : (X, y) = ∑ k, ∑ l, X k l • ((Pi.single k (Pi.single l (1:ℝ)) :
                    Fin n → Fin n → ℝ), (0 : Fin n → ℝ)) + ∑ k, y k • ((0 : Fin n → Fin n → ℝ),
                    (Pi.single k (1:ℝ) : Fin n → ℝ)) := by
                  refine Prod.ext (funext fun k => funext fun l => ?_) (funext fun k => ?_)
                  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
                  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
                conv_lhs => rw [e]
                rw [map_add, map_sum, map_sum]
                simp only [map_sum, map_smul, smul_eq_mul, hH, hh, Matrix.of_apply]
              obtain ⟨Hs, hHs⟩ : ∃ Hs : Matrix (Fin n) (Fin n) ℝ,
                  Hs = (1/2 : ℝ) • (H + Hᵀ) - s1 • B := ⟨_, rfl⟩
              have hHsT : Hsᵀ = Hs := by
                rw [hHs]; simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
                  Matrix.transpose_transpose, hBs, add_comm]
              have hact : ∀ j ∈ A, (B *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j) / a j + S j ⬝ᵥ h < 0 := by
                intro j hj
                have haj := hapos j hj
                have hcj : c j = (a j)⁻¹ := by rw [hc]; simp [hj]
                have e1 := hfu j
                rw [hfrep] at e1
                have e2 : ∑ k, ∑ l, (u j).1 k l * H k l =
                    (c j / 2) * (S j ⬝ᵥ (H *ᵥ w j)) + (c j / 2) * (w j ⬝ᵥ (H *ᵥ S j)) := by
                  rw [← hsum2]
                  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                  rw [hu]; ring
                have e3 : ∑ k, (u j).2 k * h k = c j * (S j ⬝ᵥ h) := by
                  rw [hu]; simp only [dotProduct, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                rw [e2, e3] at e1
                have ew : w j = (a j)⁻¹ • (B *ᵥ S j) := by rw [hw]
                rw [ew, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
                  smul_eq_mul, hcj] at e1
                have eHs : (B *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j) = (1/2) * ((B *ᵥ S j) ⬝ᵥ (H *ᵥ S j)) +
                    (1/2) * (S j ⬝ᵥ (H *ᵥ (B *ᵥ S j))) - s1 * (a j * a j) := by
                  rw [hHs, haa, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
                    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
                    dotProduct_add, smul_eq_mul, smul_eq_mul, Matrix.mulVec_transpose]
                  rw [dotProduct_comm (B *ᵥ S j) (S j ᵥ* H), ← Matrix.dotProduct_mulVec]
                  ring
                rw [eHs]
                set X1 := S j ⬝ᵥ (H *ᵥ (B *ᵥ S j))
                set X2 := (B *ᵥ S j) ⬝ᵥ (H *ᵥ S j)
                set Y := S j ⬝ᵥ h
                have e4 : (a j)⁻¹ * ((X1 + X2) / 2 * (a j)⁻¹ + Y) < s1 := by
                  convert e1 using 1; ring
                rw [inv_mul_lt_iff₀ haj] at e4
                have e5 : ((1/2) * X2 + (1/2) * X1 - s1 * (a j * a j)) / a j =
                    (X1 + X2) / 2 * (a j)⁻¹ - s1 * a j := by
                  field_simp; ring
                rw [e5]; linarith
              have hTpos : 0 < (B⁻¹ * Hs).trace := by
                have e1 := hfT
                rw [hT, hfrep] at e1
                simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at e1
                have e2 : ∑ k, ∑ l, B⁻¹ k l / n * H k l = (1 / n) * (B⁻¹ * Hᵀ).trace := by
                  rw [← htrace, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
                rw [e2] at e1
                have e3 : (B⁻¹ * H).trace = (B⁻¹ * Hᵀ).trace := by
                  rw [← Matrix.trace_transpose, Matrix.transpose_mul, hBiT, Matrix.trace_mul_comm]
                have e4 : (B⁻¹ * Hs).trace = (B⁻¹ * Hᵀ).trace - s1 * n := by
                  rw [hHs, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add,
                    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, e3,
                    hBinv', Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
                  ring
                rw [e4]
                rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hn'] at e1
                linarith
              obtain ⟨cm, hcm, hcmB⟩ : ∃ cm > 0, ∀ x : Fin n → ℝ, cm * ‖x‖^2 ≤ x ⬝ᵥ (B *ᵥ x) := by
                have hne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
                  ⟨Pi.single ⟨0, hn⟩ 1, by simp [Pi.norm_single]⟩
                obtain ⟨x0, hx0s, hx0m⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hne
                  (Continuous.continuousOn (by fun_prop : Continuous fun x : Fin n → ℝ => x ⬝ᵥ (B *ᵥ x)))
                have hx0ne : x0 ≠ 0 := by rintro rfl; simp at hx0s
                refine ⟨x0 ⬝ᵥ (B *ᵥ x0), by simpa using hBpd.dotProduct_mulVec_pos hx0ne, fun x => ?_⟩
                by_cases hx : x = 0
                · subst hx; simp
                · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
                  have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
                    simp [norm_smul, hnx.ne']
                  have := isMinOn_iff.mp hx0m _ hy
                  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
                  have e : ‖x‖⁻¹ * (‖x‖⁻¹ * (x ⬝ᵥ (B *ᵥ x))) = (x ⬝ᵥ (B *ᵥ x)) / ‖x‖^2 := by
                    field_simp
                  rw [e, le_div_iff₀ (by positivity)] at this
                  exact this
              obtain ⟨CH, hCHdef⟩ : ∃ CH : ℝ, CH = ∑ k, ∑ l, |Hs k l| := ⟨_, rfl⟩
              have hCH0 : 0 ≤ CH := by
                rw [hCHdef]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
              have hCH : ∀ x : Fin n → ℝ, -(CH * ‖x‖^2) ≤ x ⬝ᵥ (Hs *ᵥ x) := by
                intro x
                rw [hCHdef]
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
                  ← Finset.sum_neg_distrib]
                apply Finset.sum_le_sum; intro k _; apply Finset.sum_le_sum; intro l _
                have hk := norm_le_pi_norm x k
                have hl := norm_le_pi_norm x l
                rw [Real.norm_eq_abs] at hk hl
                have : |x k * (Hs k l * x l)| ≤ |Hs k l| * ‖x‖^2 := by
                  rw [abs_mul, abs_mul]
                  calc |x k| * (|Hs k l| * |x l|) ≤ ‖x‖ * (|Hs k l| * ‖x‖) := by gcongr
                    _ = _ := by ring
                linarith [neg_abs_le (x k * (Hs k l * x l))]
              have Epsd : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), (B + ε • Hs).PosSemidef := by
                have hsmall : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ε < cm / (CH + 1) :=
                  Filter.Eventually.filter_mono nhdsWithin_le_nhds
                    (eventually_lt_nhds (by positivity : (0:ℝ) < cm / (CH + 1)))
                filter_upwards [hsmall, eventually_mem_nhdsWithin] with ε hε hε0
                have hε0' : (0:ℝ) < ε := hε0
                refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
                · show (B + ε • Hs)ᴴ = B + ε • Hs
                  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
                    Matrix.transpose_smul, hBs, hHsT]
                · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
                    dotProduct_smul, smul_eq_mul]
                  have h1 := hcmB x
                  have h2 := mul_le_mul_of_nonneg_left (hCH x) hε0'.le
                  have h3 : ε * CH ≤ cm := by
                    rw [lt_div_iff₀ (by positivity)] at hε; linarith
                  have h4 : 0 ≤ (cm - ε * CH) * ‖x‖^2 := mul_nonneg (by linarith) (by positivity)
                  linarith
              have Edet : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), B.det < (B + ε • Hs).det := by
                have hfac : ∀ ε : ℝ, B + ε • Hs = B * (1 + ε • (B⁻¹ * Hs)) := fun ε => by
                  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hBinv,
                    Matrix.one_mul]
                obtain ⟨P, hP⟩ : ∃ P : Polynomial ℝ, P = (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
                    (B⁻¹ * Hs).map Polynomial.C)).divX.divX := ⟨_, rfl⟩
                have hdet_eq : ∀ ε : ℝ, (B + ε • Hs).det =
                    B.det * (1 + (B⁻¹ * Hs).trace * ε + P.eval ε * ε^2) := fun ε => by
                  rw [hfac, Matrix.det_mul, Matrix.det_one_add_smul, hP]
                have hg : Filter.Tendsto (fun ε : ℝ => (B⁻¹ * Hs).trace + P.eval ε * ε) (nhds 0)
                    (nhds ((B⁻¹ * Hs).trace)) := by
                  have : Continuous (fun ε : ℝ => (B⁻¹ * Hs).trace + P.eval ε * ε) :=
                    continuous_const.add ((P.continuous).mul continuous_id)
                  simpa using this.tendsto 0
                filter_upwards [(hg.eventually (lt_mem_nhds hTpos)).filter_mono nhdsWithin_le_nhds,
                  eventually_mem_nhdsWithin] with ε hε hε0
                have hε0' : (0:ℝ) < ε := hε0
                rw [hdet_eq]
                have hdB := hBpd.det_pos
                have : 0 < B.det * (ε * ((B⁻¹ * Hs).trace + P.eval ε * ε)) :=
                  mul_pos hdB (mul_pos hε0' hε)
                have e : B.det * (1 + (B⁻¹ * Hs).trace * ε + P.eval ε * ε^2) =
                    B.det + B.det * (ε * ((B⁻¹ * Hs).trace + P.eval ε * ε)) := by ring
                rw [e]; linarith
              have hexp : ∀ j (ε : ℝ), ((B + ε • Hs) *ᵥ S j) ⬝ᵥ ((B + ε • Hs) *ᵥ S j) =
                  a j * a j + 2 * ε * ((B *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j)) +
                    ε^2 * ((Hs *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j)) := by
                intro j ε
                rw [haa]
                simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, add_dotProduct,
                  dotProduct_smul, smul_dotProduct, smul_eq_mul]
                rw [dotProduct_comm (Hs *ᵥ S j) (B *ᵥ S j)]; ring
              have hexp2 : ∀ j (ε : ℝ), (n:ℝ) * (S j ⬝ᵥ (d + (ε / n) • h)) =
                  n * (S j ⬝ᵥ d) + ε * (S j ⬝ᵥ h) := by
                intro j ε; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; field_simp
              have Econ : ∀ᶠ ε : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ j,
                  √(((B + ε • Hs) *ᵥ S j) ⬝ᵥ ((B + ε • Hs) *ᵥ S j)) + (n:ℝ) * (S j ⬝ᵥ (d + (ε / (n:ℝ)) • h))
                    ≤ (n:ℝ) * t j := by
                refine Filter.eventually_all.mpr fun j => ?_
                by_cases hS : S j = 0
                · exact Filter.Eventually.of_forall fun ε => by simpa [hS] using hf j
                by_cases hjA : j ∈ A
                · have haj := hapos j hjA
                  have hact_j := hact j hjA
                  have hfeq := hfeqA j hjA
                  have hg : Filter.Tendsto (fun ε : ℝ => (B *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j) / a j + S j ⬝ᵥ h +
                      ε * ((Hs *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j)) / (2 * a j)) (nhds 0)
                      (nhds ((B *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j) / a j + S j ⬝ᵥ h)) := by
                    have : Continuous (fun ε : ℝ => (B *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j) / a j + S j ⬝ᵥ h +
                      ε * ((Hs *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j)) / (2 * a j)) := by fun_prop
                    simpa using this.tendsto 0
                  filter_upwards [(hg.eventually (gt_mem_nhds hact_j)).filter_mono nhdsWithin_le_nhds,
                    eventually_mem_nhdsWithin] with ε hε hε0
                  have hε0' : (0:ℝ) < ε := hε0
                  have hy0 := hdnn ((B + ε • Hs) *ᵥ S j)
                  rw [hexp j ε] at hy0 ⊢
                  rw [hexp2 j ε]
                  set p := (B *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j)
                  set q := (Hs *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j)
                  have hsq : √(a j * a j + 2 * ε * p + ε^2 * q) ≤
                      (a j * a j + 2 * ε * p + ε^2 * q + a j ^ 2) / (2 * a j) := by
                    rw [le_div_iff₀ (by positivity)]
                    linarith [Real.sq_sqrt hy0, sq_nonneg (√(a j * a j + 2 * ε * p + ε^2 * q) - a j)]
                  have e : (a j * a j + 2 * ε * p + ε^2 * q + a j ^ 2) / (2 * a j) =
                      a j + ε * (p / a j + ε * q / (2 * a j)) := by
                    field_simp; ring
                  rw [e] at hsq
                  have : ε * (p / a j + S j ⬝ᵥ h + ε * q / (2 * a j)) < 0 :=
                    mul_neg_of_pos_of_neg hε0' hε
                  have e2 : ε * (p / a j + S j ⬝ᵥ h + ε * q / (2 * a j)) =
                      ε * (p / a j + ε * q / (2 * a j)) + ε * (S j ⬝ᵥ h) := by ring
                  linarith
                · have hlt : √((B *ᵥ S j) ⬝ᵥ (B *ᵥ S j)) + (n:ℝ) * (S j ⬝ᵥ d) < (n:ℝ) * t j :=
                    lt_of_le_of_ne (hf j) (fun heq => hjA ((hmemA j).mpr ⟨hS, heq⟩))
                  rw [← haa] at hlt
                  have hg : Filter.Tendsto (fun ε : ℝ => √(a j * a j + 2 * ε * ((B *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j)) +
                      ε^2 * ((Hs *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j))) + (n * (S j ⬝ᵥ d) + ε * (S j ⬝ᵥ h))) (nhds 0)
                      (nhds (√(a j * a j) + n * (S j ⬝ᵥ d))) := by
                    have : Continuous (fun ε : ℝ => √(a j * a j + 2 * ε * ((B *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j)) +
                      ε^2 * ((Hs *ᵥ S j) ⬝ᵥ (Hs *ᵥ S j))) + (n * (S j ⬝ᵥ d) + ε * (S j ⬝ᵥ h))) := by
                      fun_prop
                    simpa using this.tendsto 0
                  filter_upwards [(hg.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds]
                    with ε hε
                  rw [hexp j ε, hexp2 j ε]; linarith
              obtain ⟨ε, hε0, h1, h2, h3⟩ := (eventually_mem_nhdsWithin.and
                (Epsd.and (Econ.and Edet))).exists
              exact absurd (hmaxK _ _ h1 h2) (not_le.mpr h3)
            obtain ⟨ρ, hρS, hρT⟩ := hTC
            have hsumform : ∑ j, ρ j • u j = T := by
              rw [← hρT, hFl, Fintype.linearCombination_apply]
            have hmat : ∀ k l, ∑ j, ρ j * (c j * (S j k * w j l + w j k * S j l) / 2) = B⁻¹ k l / n := by
              intro k l
              have := congrArg (fun z => z.1 k l) hsumform
              simpa [Prod.fst_sum, Finset.sum_apply, hu, hT] using this
            have hvec : ∀ k, ∑ j, ρ j * (c j * S j k) = 0 := by
              intro k
              have := congrArg (fun z => z.2 k) hsumform
              simpa [Prod.snd_sum, Finset.sum_apply, hu, hT] using this
            have hc0 : ∀ j, 0 ≤ c j := by
              intro j; rw [hc]; dsimp only; split_ifs with hj
              · exact inv_nonneg.mpr (hapos j hj).le
              · exact le_rfl
            have hcA : ∀ j, j ∉ A → c j = 0 := by intro j hj; rw [hc]; simp [hj]
            obtain ⟨ρ', hρ'⟩ : ∃ ρ' : Fin m → ℝ, ρ' = fun j => n * ρ j * c j := ⟨_, rfl⟩
            have hρ'0 : ∀ j, 0 ≤ ρ' j := fun j => by
              rw [hρ']; exact mul_nonneg (mul_nonneg hn'.le (hρS.1 j)) (hc0 j)
            have hρ'A : ∀ j, j ∉ A → ρ' j = 0 := fun j hj => by rw [hρ']; simp [hcA j hj]
            obtain ⟨Λ, hΛ⟩ : ∃ Λ : Matrix (Fin m) (Fin n) ℝ, Λ = Matrix.of fun j l => -(ρ' j * w j l) :=
              ⟨_, rfl⟩
            have hΛj : ∀ j, Λ j = -(ρ' j) • w j := fun j => by ext l; simp [hΛ]
            have hM : -((1/2:ℝ) • (Sᵀ * Λ + Λᵀ * S)) = B⁻¹ := by
              ext k l
              have := hmat k l
              simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
                Matrix.transpose_apply, hΛ, Matrix.of_apply, smul_eq_mul]
              rw [show B⁻¹ k l = n * (B⁻¹ k l / n) by field_simp, ← this, Finset.mul_sum,
                ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ => by rw [hρ']; ring
            have hSρ : Sᵀ *ᵥ ρ' = 0 := by
              ext k
              have := hvec k
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
              rw [show (0:ℝ) = n * 0 by ring, ← this, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by rw [hρ']; ring
            have hww : ∀ j ∈ A, w j ⬝ᵥ w j = 1 := by
              intro j hj
              rw [hw]; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
              rw [← haa j]; field_simp [(hapos j hj).ne']
            have hΛnorm : ∀ j, √(Λ j ⬝ᵥ Λ j) ≤ ρ' j := by
              intro j
              rw [hΛj, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              by_cases hj : j ∈ A
              · rw [hww j hj]
                have : -ρ' j * (-ρ' j * 1) = ρ' j * ρ' j := by ring
                rw [this, Real.sqrt_mul_self (hρ'0 j)]
              · rw [hρ'A j hj]; simp
            have hΛBS : ∀ j, -(Λ j ⬝ᵥ (B *ᵥ S j)) = ρ' j * a j := by
              intro j
              rw [hΛj, smul_dotProduct, smul_eq_mul]
              by_cases hj : j ∈ A
              · rw [hw]; simp only [smul_dotProduct, smul_eq_mul]
                rw [← haa j]; field_simp [(hapos j hj).ne']
              · rw [hρ'A j hj]; simp
            have hρt : (n:ℝ) * (ρ' ⬝ᵥ t) = n := by
              have e1 : ∀ j, ρ' j * (n * t j) = ρ' j * a j + n * (ρ' j * (S j ⬝ᵥ d)) := by
                intro j
                by_cases hj : j ∈ A
                · rw [← hfeqA j hj]; ring
                · rw [hρ'A j hj]; ring
              have e2 := hSd ρ' d hSρ
              have e3 : (B * B⁻¹).trace = n := by
                rw [hBinv, Matrix.trace_one, Fintype.card_fin]
              have e4 := hTr B Λ hBs
              rw [hM, e3] at e4
              have : (n:ℝ) * (ρ' ⬝ᵥ t) = ∑ j, ρ' j * (n * t j) := by
                simp only [dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
              rw [this, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, ← Finset.mul_sum,
                e2, mul_zero, add_zero, e4, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ => (hΛBS j).symm
            refine ⟨Λ, ρ', hSρ, hΛnorm, by rw [hM]; exact hBpd.inv, ?_⟩
            rw [hM, hρt, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
            ring
        have hP : logVolSmvie S t = ((Real.log B.det : ℝ) : EReal) := by
          apply le_antisymm
          · refine iSup_le fun B' => iSup_le fun d' => iSup_le fun h' => ?_
            exact EReal.coe_le_coe_iff.mpr
              (Real.log_le_log h'.1.det_pos (hmax B' d' h'.1 h'.2))
          · exact le_iSup_of_le B (le_iSup_of_le d (le_iSup_of_le ⟨hB, hf⟩ le_rfl))
        have hD : dual29Value S t = ((Real.log B.det : ℝ) : EReal) := by
          apply le_antisymm
          · exact iInf_le_of_le Λ (iInf_le_of_le ρ (iInf_le_of_le ⟨h1, h2, h3⟩ (le_of_eq (by rw [hobj]))))
          · refine le_iInf fun Λ' => le_iInf fun ρ' => le_iInf fun h' => ?_
            exact EReal.coe_le_coe_iff.mpr (hWeak B d hB hf Λ' ρ' h'.1 h'.2.1 h'.2.2)
        rw [hP, hD]
