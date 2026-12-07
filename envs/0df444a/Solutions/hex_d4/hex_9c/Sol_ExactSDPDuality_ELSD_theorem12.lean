-- Prove2me | solution 1 for ExactSDPDuality.ELSD.theorem12
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:14:09.602467+00:00
-- url     : https://prove2.me/submissions/bfe417d0-161f-44dc-8edb-a29089ee108b

import Mathlib
import Definitions.hex_9f.hex_95.Def_ExactSDPDuality_ELSD_Model

open Matrix

open ExactSDPDuality
open ExactSDPDuality.ELSD

/-- Theorem 12 (Ramana 1997, p. 143): if `G` contains the origin, then for every `k ≥ m − 1`,
`G° = {Q*(U + W) | W ∈ 𝒲ₖ, U ⪰ 0, U • Q₀ ≤ 1}`. -/
theorem solution {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hQ0 : Q0.IsSymm) (hQ : ∀ i, (Q i).IsSymm)
    (h0 : (0 : Fin m → ℝ) ∈ feasibleSet Q0 Q) (k : ℕ) (hk : m - 1 ≤ k) :
    polar (feasibleSet Q0 Q) =
      {y | ∃ U W : Matrix (Fin n) (Fin n) ℝ,
        W ∈ Wset Q0 Q k ∧ U.PosSemidef ∧ frob U Q0 ≤ 1 ∧ Qstar Q (U + W) = y} := by
          have frob_gram_eq : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ), frob (Bᵀ * B) A = ∑ k, B k ⬝ᵥ (A *ᵥ B k) := by
            intro n A B
            unfold frob
            simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
          have frob_gram_nonneg : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef), 0 ≤ frob (Bᵀ * B) A := by
            intro n A B hA
            rw [frob_gram_eq]
            refine Finset.sum_nonneg fun k _ => ?_
            have := hA.dotProduct_mulVec_nonneg (B k)
            simpa using this
          have frob_gram_zero : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (h : frob (Bᵀ * B) A = 0), A * Bᵀ = 0 := by
            intro n A B hA h
            rw [frob_gram_eq] at h
            have hk : ∀ k, B k ⬝ᵥ (A *ᵥ B k) = 0 := by
              intro k
              have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
                have := hA.dotProduct_mulVec_nonneg (B k); simpa using this)).1 h k (Finset.mem_univ _)
              exact h2
            have hv : ∀ k, A *ᵥ B k = 0 := by
              intro k
              have := (hA.dotProduct_mulVec_zero_iff (B k)).1 (by simpa using hk k)
              exact this
            ext i k
            have := congrFun (hv k) i
            simpa [mul_apply, mulVec, dotProduct] using this
          have psd_factor : ∀ {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.PosSemidef), ∃ B : Matrix (Fin n) (Fin n) ℝ, E = Bᵀ * B := by
            intro n E hE
            set u := hE.1.eigenvectorUnitary
            have hspec := hE.1.spectral_theorem
            rw [Unitary.conjStarAlgAut_apply] at hspec
            refine ⟨diagonal (fun i => Real.sqrt (hE.1.eigenvalues i)) * (star u : Matrix (Fin n) (Fin n) ℝ), ?_⟩
            have hst : (star u : Matrix (Fin n) (Fin n) ℝ)ᵀ = (u : Matrix (Fin n) (Fin n) ℝ) := by
              rw [← conjTranspose_eq_transpose_of_trivial, ← Unitary.coe_star, ← Matrix.star_eq_conjTranspose]
              simp
            rw [transpose_mul, hst, diagonal_transpose]
            conv_lhs => rw [hspec]
            rw [show (u : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i => Real.sqrt (hE.1.eigenvalues i)) *
                (diagonal (fun i => Real.sqrt (hE.1.eigenvalues i)) * (star u : Matrix (Fin n) (Fin n) ℝ)) =
                (u : Matrix (Fin n) (Fin n) ℝ) * (diagonal (fun i => Real.sqrt (hE.1.eigenvalues i)) *
                diagonal (fun i => Real.sqrt (hE.1.eigenvalues i))) * (star u : Matrix (Fin n) (Fin n) ℝ) by
                simp only [mul_assoc]]
            rw [diagonal_mul_diagonal]
            congr 2
            congr 1
            funext i
            simp [Real.mul_self_sqrt (hE.eigenvalues_nonneg i)]
          have proj_exists : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ), ∃ P Z : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P ∧ B * P = 0 ∧ 1 - P = Bᵀ * Z := by
            intro n B
            have hE : (Bᵀ * B).IsHermitian := by
              have := (posSemidef_conjTranspose_mul_self B).1
              simpa [conjTranspose_eq_transpose_of_trivial] using this
            set φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hE.eigenvectorUnitary
            have hspec : Bᵀ * B = φ (diagonal (RCLike.ofReal ∘ hE.eigenvalues)) := hE.spectral_theorem
            set d : Fin n → ℝ := RCLike.ofReal ∘ hE.eigenvalues
            let p : Fin n → ℝ := fun i => if d i = 0 then 1 else 0
            let q : Fin n → ℝ := fun i => if d i = 0 then 0 else (d i)⁻¹
            refine ⟨φ (diagonal p), B * φ (diagonal q), ?_, ?_, ?_⟩
            · rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose, ← map_star]
              congr 1
              rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
              simp
            · have hEP : (Bᵀ * B) * φ (diagonal p) = 0 := by
                rw [hspec, ← map_mul, diagonal_mul_diagonal]
                have : (fun i => d i * p i) = 0 := by
                  funext i; simp only [p]; split_ifs with h <;> simp [h]
                rw [this]; simp
              have hPt : (φ (diagonal p))ᵀ = φ (diagonal p) := by
                rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose, ← map_star]
                congr 1
                rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
                simp
              have h0 : (B * φ (diagonal p))ᴴ * (B * φ (diagonal p)) = 0 := by
                rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hPt]
                rw [show φ (diagonal p) * Bᵀ * (B * φ (diagonal p)) =
                  φ (diagonal p) * ((Bᵀ * B) * φ (diagonal p)) by simp only [mul_assoc]]
                rw [hEP, mul_zero]
              exact conjTranspose_mul_self_eq_zero.1 h0
            · rw [← mul_assoc, hspec, ← map_mul, diagonal_mul_diagonal, ← map_one φ, ← map_sub,
                ← diagonal_one, diagonal_sub]
              congr 2
              funext i
              simp only [p, q]
              split_ifs with h
              · simp [h]
              · simp [h]
          have wa_frob_lin2 : ∀ {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ), frob A (a • X + b • Y) = a * frob A X + b * frob A Y := by
            intro n A X Y a b
            simp only [frob, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring
          have wa_frob_lin1 : ∀ {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ), frob (a • X + b • Y) A = a * frob X A + b * frob Y A := by
            intro n A X Y a b
            simp only [frob, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring
          have wa_frob_comm' : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ), frob A B = frob B A := by
            intro n A B
            simp only [frob, mul_comm]
          have wa_qstar_lin : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ), Qstar Q (a • X + b • Y) = a • Qstar Q X + b • Qstar Q Y := by
            intro n m Q X Y a b
            funext l
            simp only [Qstar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wa_frob_lin1]
          have wa_qsharp_lin : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) (hX : QsharpZero Q0 Q X) (hY : QsharpZero Q0 Q Y), QsharpZero Q0 Q (a • X + b • Y) := by
            intro n m Q0 Q X Y a b hX hY
            refine ⟨?_, ?_⟩
            · rw [wa_frob_lin2, hX.1, hY.1]; ring
            · rw [wa_qstar_lin, hX.2, hY.2]; simp
          have wa_gram_psd : ∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ), (W * Wᵀ).PosSemidef := by
            intro n W
            have := posSemidef_self_mul_conjTranspose W
            simpa [conjTranspose_eq_transpose_of_trivial] using this
          have wa_comb_seq : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (U W U' W' : ℕ → Matrix (Fin n) (Fin n) ℝ) (h : IsCSeq Q0 Q k U W) (h' : IsCSeq Q0 Q k U' W') (p q : ℕ → ℝ) (hp : ∀ i, 1 ≤ i → i ≤ k → 2 * p i ^ 2 ≤ p (i - 1)) (hq : ∀ i, 1 ≤ i → i ≤ k → 2 * q i ^ 2 ≤ q (i - 1)), IsCSeq Q0 Q k (fun i => p (i - 1) • U i + q (i - 1) • U' i)
                (fun i => p i • W i + q i • W' i) := by
            intro n m Q0 Q k U W U' W' h h' p q hp hq
            obtain ⟨hU0, hW0, hs⟩ := h
            obtain ⟨hU0', hW0', hs'⟩ := h'
            refine ⟨by simp [hU0, hU0'], by simp [hW0, hW0'], fun i hi hik => ⟨?_, ?_⟩⟩
            · have := wa_qsharp_lin Q0 Q _ _ (p (i - 1)) (q (i - 1)) (hs i hi hik).1 (hs' i hi hik).1
              convert this using 1
              simp only [smul_add]; abel
            · have h1 := (hs i hi hik).2
              have h2 := (hs' i hi hik).2
              have hpi := hp i hi hik
              have hqi := hq i hi hik
              have hp0 : 0 ≤ p (i - 1) := le_trans (by positivity) hpi
              have hq0 : 0 ≤ q (i - 1) := le_trans (by positivity) hqi
              have key : p (i - 1) • U i + q (i - 1) • U' i -
                  (p i • W i + q i • W' i) * (p i • W i + q i • W' i)ᵀ =
                  p (i - 1) • (U i - W i * (W i)ᵀ) + q (i - 1) • (U' i - W' i * (W' i)ᵀ) +
                  (p (i - 1) - 2 * p i ^ 2) • (W i * (W i)ᵀ) +
                  (q (i - 1) - 2 * q i ^ 2) • (W' i * (W' i)ᵀ) +
                  (p i • W i - q i • W' i) * (p i • W i - q i • W' i)ᵀ := by
                simp only [transpose_add, transpose_sub, transpose_smul, add_mul, mul_add, sub_mul,
                  mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, sub_smul, smul_smul]
                module
              rw [key]
              refine (((PosSemidef.add (PosSemidef.add (h1.smul hp0) (h2.smul hq0))
                ((wa_gram_psd _).smul (by linarith))).add ((wa_gram_psd _).smul (by linarith))).add
                (wa_gram_psd _))
          have wa_zero_seq : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ), IsCSeq Q0 Q k (fun _ => 0) (fun _ => 0) := by
            intro n m Q0 Q k
            refine ⟨rfl, rfl, fun i _ _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
            · simp [frob]
            · funext l; simp [Qstar, frob]
            · simpa using (PosSemidef.zero : PosSemidef (0 : Matrix (Fin n) (Fin n) ℝ))
          have wa_gamma_lem : ∀ (k : ℕ) (a : ℝ), (∀ i, 1 ≤ i → i ≤ k →
                2 * (Nat.rec (motive := fun _ => ℝ) a (fun _ g => 2 * g ^ 2) (k - i)) ^ 2 ≤
                  Nat.rec (motive := fun _ => ℝ) a (fun _ g => 2 * g ^ 2) (k - (i - 1))) ∧
              Nat.rec (motive := fun _ => ℝ) a (fun _ g => 2 * g ^ 2) (k - k) = a := by
            intro k a
            refine ⟨fun i hi hik => ?_, by simp⟩
            have : k - (i - 1) = (k - i) + 1 := by omega
            rw [this]
          have wset_zero : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ), (0 : Matrix (Fin n) (Fin n) ℝ) ∈ Wset Q0 Q k := by
            intro n m Q0 Q k
            exact ⟨_, _, wa_zero_seq Q0 Q k, rfl⟩
          have wset_add : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℝ) (h1 : W1 ∈ Wset Q0 Q k) (h2 : W2 ∈ Wset Q0 Q k), W1 + W2 ∈ Wset Q0 Q k := by
            intro n m Q0 Q k W1 W2 h1 h2
            obtain ⟨U, W, h, rfl⟩ := h1
            obtain ⟨U', W', h', rfl⟩ := h2
            obtain ⟨g1, g2⟩ := wa_gamma_lem k 1
            refine ⟨_, _, wa_comb_seq Q0 Q k U W U' W' h h' _ _ g1 g1, ?_⟩
            simp only [g2, one_smul]
          have wset_smul : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (c : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (h : W ∈ Wset Q0 Q k), c • W ∈ Wset Q0 Q k := by
            intro n m Q0 Q k c W h
            obtain ⟨U, W, h, rfl⟩ := h
            obtain ⟨g1, g2⟩ := wa_gamma_lem k c
            refine ⟨_, _, wa_comb_seq Q0 Q k U W _ _ h (wa_zero_seq Q0 Q k) _ (fun _ => 0) g1
              (fun _ _ _ => by simp), ?_⟩
            simp only [g2, smul_zero, add_zero]
          have wset_mono : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (h : W ∈ Wset Q0 Q k), W ∈ Wset Q0 Q (k + 1) := by
            intro n m Q0 Q k W h
            obtain ⟨U, W, ⟨hU0, hW0, hs⟩, rfl⟩ := h
            refine ⟨fun i => U (i - 1), fun i => W (i - 1), ⟨by simpa using hU0, by simpa using hW0,
              fun i hi hik => ?_⟩, by simp⟩
            rcases Nat.lt_or_ge i 2 with h2 | h2
            · have : i = 1 := by omega
              subst this
              simp only [Nat.sub_self, hU0, hW0, add_zero, zero_mul, sub_zero]
              simpa using (wa_zero_seq Q0 Q 1).2.2 1 le_rfl le_rfl
            · have := hs (i - 1) (by omega) (by omega)
              simpa [show i - 1 - 1 = i - 2 by omega] using this
          have wa_frob_sub_right : ∀ {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) ℝ), frob A (X - Y) = frob A X - frob A Y := by
            intro n A X Y
            have := wa_frob_lin2 A X Y 1 (-1)
            simp only [one_smul, neg_smul, one_mul, neg_one_mul] at this
            rw [sub_eq_add_neg, this]; ring
          have wa_frob_sub_left : ∀ {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) ℝ), frob (X - Y) A = frob X A - frob Y A := by
            intro n A X Y
            rw [wa_frob_comm', wa_frob_sub_right, wa_frob_comm' A, wa_frob_comm' A]
          have wa_frob_qhat : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ), frob X (Qhat Q x) = ∑ l, x l * frob X (Q l) := by
            intro n m Q X x
            simp only [frob, Qhat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            conv_rhs => rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro l _
            ring
          have wa_frob_qaff_zero : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) (hX : QsharpZero Q0 Q X), frob X (Qaff Q0 Q x) = 0 := by
            intro n m Q0 Q X x hX
            unfold Qaff
            rw [wa_frob_sub_right, wa_frob_qhat, wa_frob_comm', hX.1]
            have h2 : ∀ l, frob X (Q l) = 0 := fun l => congrFun hX.2 l
            simp [h2]
          have wa_frob_of_mul_zero : ∀ {n : ℕ} (M W : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ = M) (h : M * W = 0), frob W M = 0 := by
            intro n M W hM h
            have hd : ∀ j, (M * W) j j = 0 := by intro j; rw [h]; rfl
            have : frob W M = ∑ j, (M * W) j j := by
              simp only [frob, Matrix.mul_apply]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro i _
              have : M j i = M i j := by
                have := congrFun (congrFun hM i) j
                simpa [Matrix.transpose_apply] using this
              rw [this]; ring
            rw [this]; simp [hd]
          have seq_kill : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (hQ0 : Q0.IsSymm) (hQ : ∀ i, (Q i).IsSymm) (x : Fin m → ℝ) (hx : x ∈ feasibleSet Q0 Q) (k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (hW : W ∈ Wset Q0 Q k), Qaff Q0 Q x * W = 0 := by
            intro n m Q0 Q hQ0 hQ x hx k W hW
            obtain ⟨U, W, ⟨hU0, hW0, hs⟩, rfl⟩ := hW
            set M := Qaff Q0 Q x with hMdef
            have hMp : M.PosSemidef := hx
            have hMs : Mᵀ = M := by
              have := hMp.1
              simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
            have key : ∀ i, i ≤ k → M * W i = 0 := by
              intro i
              induction i with
              | zero => intro _; rw [hW0]; simp
              | succ i ih =>
                intro hik
                have hprev := ih (by omega)
                obtain ⟨hq, hpsd⟩ := hs (i + 1) (by omega) hik
                simp only [Nat.add_sub_cancel] at hq
                have h1 : frob (U (i + 1) + W i) M = 0 := wa_frob_qaff_zero Q0 Q _ x hq
                have h2 : frob (W i) M = 0 := wa_frob_of_mul_zero M (W i) hMs hprev
                have h3 : frob (U (i + 1)) M = 0 := by
                  have := wa_frob_lin1 M (U (i + 1)) (W i) 1 1
                  simp only [one_smul, one_mul] at this
                  linarith
                obtain ⟨B, hB⟩ := psd_factor _ hpsd
                have h4 := frob_gram_nonneg M B hMp
                have h5 := frob_gram_nonneg M (W (i + 1))ᵀ hMp
                rw [← hB, wa_frob_sub_left] at h4
                rw [transpose_transpose] at h5
                have h6 : frob ((W (i + 1))ᵀᵀ * (W (i + 1))ᵀ) M = 0 := by
                  rw [transpose_transpose]; linarith
                have := frob_gram_zero M _ hMp h6
                simpa using this
            exact key k le_rfl
          have wa_cs_psd : ∀ {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ), ((∑ j, ∑ i, K i j ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - K * Kᵀ).PosSemidef := by
            intro n K
            refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
            · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
                transpose_smul, transpose_one, transpose_mul]
            · intro v
              have e : star v ⬝ᵥ (((∑ j, ∑ i, K i j ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - K * Kᵀ) *ᵥ v)
                  = (∑ j, ∑ i, K i j ^ 2) * ∑ i, v i ^ 2 - ∑ j, (∑ i, K i j * v i) ^ 2 := by
                simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
                  dotProduct_sub, dotProduct_smul, smul_eq_mul]
                rw [dotProduct_mulVec, ← mulVec_transpose]
                simp only [dotProduct, mulVec, transpose_apply, sq]
              rw [e, sub_nonneg, Finset.sum_mul]
              apply Finset.sum_le_sum; intro j _
              exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          have wset_step : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (hE0 : frob (Bᵀ * B) Q0 = 0) (W' : Matrix (Fin n) (Fin n) ℝ) (hW' : W' ∈ Wset Q0 Q k) (hW'0 : frob Q0 W' = 0) (hEW : Qstar Q (Bᵀ * B) = Qstar Q W') (K : Matrix (Fin n) (Fin n) ℝ), Bᵀ * K ∈ Wset Q0 Q (k + 1) := by
            intro n m Q0 Q k B hE0 W' hW' hW'0 hEW K
            set c : ℝ := ∑ j, ∑ i, K i j ^ 2 with hc
            obtain ⟨U, W, ⟨hU0, hW0, hs⟩, hWk⟩ := wset_smul Q0 Q k (-c) W' hW'
            refine ⟨fun i => if i = k + 1 then c • (Bᵀ * B) else U i,
              fun i => if i = k + 1 then Bᵀ * K else W i, ⟨by simpa using hU0, by simpa using hW0, ?_⟩,
              by simp⟩
            intro i hi hik
            rcases Nat.lt_or_ge i (k + 1) with hlt | hge
            · have h1 : i ≠ k + 1 := by omega
              have h2 : i - 1 ≠ k + 1 := by omega
              simp only [h1, h2, if_false]
              exact hs i hi (by omega)
            · have hi' : i = k + 1 := by omega
              subst hi'
              simp only [if_true, Nat.add_sub_cancel, show k ≠ k + 1 by omega, if_false, hWk]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · have := wa_frob_lin2 Q0 (Bᵀ * B) W' c (-c)
                rw [this, wa_frob_comm', hE0, hW'0]; ring
              · have := wa_qstar_lin Q (Bᵀ * B) W' c (-c)
                rw [this, hEW]; simp
              · have h := (wa_cs_psd K).conjTranspose_mul_mul_same B
                rw [conjTranspose_eq_transpose_of_trivial] at h
                convert h using 1
                simp only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
                  Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
                try rfl
          have cs_frob_eq_trace : ∀ {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ), frob X Y = trace (Xᵀ * Y) := by
            intro n X Y
            simp only [frob, trace, diag, mul_apply, transpose_apply]
            rw [Finset.sum_comm]
          have cs_dot_Qstar : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) (U : Matrix (Fin n) (Fin n) ℝ), x ⬝ᵥ Qstar Q U = frob U (Qhat Q x) := by
            intro n m Q x U
            simp only [dotProduct, Qstar, frob, Qhat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          have cs_dual_dot : ∀ {m : ℕ} (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) (v : Fin m → ℝ), f v = (fun i => f (Pi.single i 1)) ⬝ᵥ v := by
            intro m f v
            conv_lhs => rw [pi_eq_sum_univ v]
            simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm]; congr 2; ext j; simp [Pi.single_apply, eq_comm]
          have cs_qhat_symm : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ i, (Q i).IsSymm) (x : Fin m → ℝ), (Qhat Q x)ᵀ = Qhat Q x := by
            intro n m Q hQ x
            simp only [Qhat, transpose_sum, transpose_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(hQ i).eq]
          have cs_frob_vec : ∀ {n : ℕ} (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ), frob (vecMulVec v v) A = v ⬝ᵥ (A *ᵥ v) := by
            intro n v A
            simp only [frob, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          have cs_frob_sub_smul_right : ∀ {n : ℕ} (V A M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ), frob V (A - c • M) = frob V A - c * frob V M := by
            intro n V A M c
            simp only [frob, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          have cs_frob_smul_left : ∀ {n : ℕ} (V A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ), frob (c • V) A = c * frob V A := by
            intro n V A c
            simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          have sep : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (hQ0 : Q0.IsSymm) (hQ : ∀ i, (Q i).IsSymm) (hQ0p : Q0.PosSemidef) (K : Set (Fin m → ℝ)) (hKc : Convex ℝ K) (hKcl : IsClosed K) (hK : algPolar Q0 Q ⊆ K) (y : Fin m → ℝ) (hy : y ∈ polar (feasibleSet Q0 Q)), y ∈ K := by
            intro n m Q0 Q hQ0 hQ hQ0p K hKc hKcl hK y hy
            by_contra hyK
            obtain ⟨f, u, hfK, hfy⟩ := geometric_hahn_banach_closed_point hKc hKcl hyK
            set x : Fin m → ℝ := fun i => f (Pi.single i 1) with hxdef
            have hf : ∀ z, f z = x ⬝ᵥ z := fun z => cs_dual_dot f.toLinearMap z
            have h0 : (0 : Fin m → ℝ) ∈ K := hK ⟨0, PosSemidef.zero, by simp [frob], by
              ext i; simp [Qstar, frob]⟩
            have hu : 0 < u := by have := hfK 0 h0; simpa using this
            have hU : ∀ U : Matrix (Fin n) (Fin n) ℝ, U.PosSemidef → frob U Q0 ≤ 1 →
                frob U (Qhat Q x) < u := by
              intro U hU1 hU2
              have := hfK _ (hK ⟨U, hU1, hU2, rfl⟩)
              rwa [hf, cs_dot_Qstar] at this
            have hxG : u⁻¹ • x ∈ feasibleSet Q0 Q := by
              show (Qaff Q0 Q (u⁻¹ • x)).PosSemidef
              have hQh : Qhat Q (u⁻¹ • x) = u⁻¹ • Qhat Q x := by
                simp [Qhat, Finset.smul_sum, smul_smul]
              rw [Qaff, hQh]
              refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
              · show (Q0 - u⁻¹ • Qhat Q x)ᴴ = _
                rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, hQ0.eq,
                  cs_qhat_symm Q hQ]
              · intro v
                rw [star_trivial, ← cs_frob_vec, cs_frob_sub_smul_right]
                have hV : (vecMulVec v v).PosSemidef := by
                  simpa using posSemidef_vecMulVec_self_star v
                set a := frob (vecMulVec v v) Q0
                set b := frob (vecMulVec v v) (Qhat Q x)
                have ha : 0 ≤ a := by
                  simp only [a, cs_frob_vec]
                  simpa using hQ0p.dotProduct_mulVec_nonneg v
                have hb : b ≤ u * a := by
                  rcases ha.lt_or_eq with ha' | ha'
                  · have := hU (a⁻¹ • vecMulVec v v) (hV.smul (inv_nonneg.2 ha)) (by
                      rw [cs_frob_smul_left]; simp [a, ha'.ne'])
                    rw [cs_frob_smul_left] at this
                    have := (inv_mul_lt_iff₀ ha').1 this
                    linarith
                  · by_contra hb'
                    push Not at hb'
                    have hbpos : 0 < b := by rw [← ha'] at hb'; linarith
                    have := hU ((u / b) • vecMulVec v v) (hV.smul (div_nonneg hu.le hbpos.le)) (by
                      rw [cs_frob_smul_left]; change u / b * a ≤ 1; rw [← ha']; simp)
                    rw [cs_frob_smul_left, div_mul_cancel₀ _ hbpos.ne'] at this
                    exact lt_irrefl _ this
                have : u⁻¹ * b ≤ a := by
                  rw [inv_mul_le_iff₀ hu]; linarith
                linarith
            have := hy _ hxG
            rw [smul_dotProduct, ← hf, smul_eq_mul] at this
            have h2 : 1 < u⁻¹ * f y := by rw [lt_inv_mul_iff₀ hu]; linarith
            linarith
          have cs_expand_quad : ∀ {n : ℕ} (B C A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ), trace ((t • B + s • C) * A * (t • B + s • C)ᵀ) =
                t * t * trace (B * A * Bᵀ) + t * s * trace (B * A * Cᵀ) + s * t * trace (C * A * Bᵀ)
                  + s * s * trace (C * A * Cᵀ) := by
            intro n B C A t s
            simp only [transpose_add, transpose_smul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
              trace_smul, smul_eq_mul]
            ring
          have cs_frob_gram_trace : ∀ {n : ℕ} (N A : Matrix (Fin n) (Fin n) ℝ), frob (Nᵀ * N) A = trace (N * A * Nᵀ) := by
            intro n N A
            rw [cs_frob_eq_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm,
            Matrix.mul_assoc]
          have terminal : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (hQ0 : Q0.IsSymm) (hQ : ∀ i, (Q i).IsSymm) (hQ0p : Q0.PosSemidef) (L : Submodule ℝ (Fin m → ℝ)) (hL : Module.finrank ℝ L + 1 = m) (B : Matrix (Fin n) (Fin n) ℝ) (hE0 : frob (Bᵀ * B) Q0 = 0) (hEL : Qstar Q (Bᵀ * B) ∈ L) (K : Matrix (Fin n) (Fin n) ℝ) (hK : Qstar Q (Bᵀ * K) ∉ L) (y : Fin m → ℝ), ∃ U : Matrix (Fin n) (Fin n) ℝ, U.PosSemidef ∧ frob U Q0 ≤ 1 ∧ y - Qstar Q U ∈ L := by
            intro n m Q0 Q hQ0 hQ hQ0p L hL B hE0 hEL K hK y
            obtain ⟨f, hfr, hfL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hK inferInstance
            have hLker : L ≤ LinearMap.ker f := by
              intro l hl
              have : f l ∈ L.map f := Submodule.mem_map_of_mem hl
              rw [hfL] at this
              simpa using this
            have hkerL : ∀ v, f v = 0 → v ∈ L := by
              have hlt : LinearMap.ker f < ⊤ := by
                rw [lt_top_iff_ne_top]
                intro h
                apply hfr
                have : Qstar Q (Bᵀ * K) ∈ LinearMap.ker f := by rw [h]; trivial
                simpa using this
              have h1 := Submodule.finrank_lt (lt_top_iff_ne_top.1 hlt)
              have h2 := Submodule.finrank_mono hLker
              rw [Module.finrank_fin_fun] at h1
              have heq : L = LinearMap.ker f := Submodule.eq_of_le_of_finrank_eq hLker (by omega)
              intro v hv
              rw [heq]; exact hv
            set x0 : Fin m → ℝ := fun i => f (Pi.single i 1)
            set M := Qhat Q x0 with hM
            have hfU : ∀ U, f (Qstar Q U) = frob U M := fun U => by
              rw [cs_dual_dot f, cs_dot_Qstar]
            have hMs : Mᵀ = M := cs_qhat_symm Q hQ x0
            have hQB : Q0 * Bᵀ = 0 := frob_gram_zero Q0 B hQ0p hE0
            have hBQ : B * Q0 = 0 := by
              have := congrArg transpose hQB
              rwa [transpose_mul, transpose_transpose, hQ0.eq, transpose_zero] at this
            set C := B * M with hC
            -- trace(B M Bᵀ) = 0
            have hBMB : trace (B * M * Bᵀ) = 0 := by
              have := hfU (Bᵀ * B)
              rw [hLker hEL] at this
              rw [← cs_frob_gram_trace]; exact this.symm
            have hCne : C ≠ 0 := by
              intro h0
              apply hfr
              rw [hfU, cs_frob_eq_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc,
                show B * M = C from rfl, h0]
              simp
            set q := trace (C * Cᵀ) with hq
            have hqpos : 0 < q := by
              have h1 : 0 ≤ q := by
                have := (posSemidef_self_mul_conjTranspose C).trace_nonneg
                simpa [conjTranspose_eq_transpose_of_trivial] using this
              rcases h1.lt_or_eq with h | h
              · exact h
              · exfalso; apply hCne
                have := (trace_mul_conjTranspose_self_eq_zero_iff (A := C)).1
                apply this
                simpa [conjTranspose_eq_transpose_of_trivial] using h.symm
            set c0 := trace (C * Q0 * Cᵀ) with hc0
            have hc0n : 0 ≤ c0 := by
              rw [hc0, ← cs_frob_gram_trace]; exact frob_gram_nonneg Q0 C hQ0p
            set c1 := trace (C * M * Cᵀ)
            set s : ℝ := 1 / (c0 + 1) with hs
            have hspos : 0 < s := by positivity
            set t : ℝ := (f y - s * s * c1) / (2 * s * q) with ht
            set N := t • B + s • C
            refine ⟨Nᵀ * N, ?_, ?_, ?_⟩
            · simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self N
            · rw [cs_frob_gram_trace, cs_expand_quad]
              have e1 : B * Q0 * Bᵀ = 0 := by rw [hBQ]; simp
              have e2 : B * Q0 * Cᵀ = 0 := by rw [hBQ]; simp
              have e3 : C * Q0 * Bᵀ = 0 := by rw [Matrix.mul_assoc, hQB]; simp
              rw [e1, e2, e3, ← hc0]
              simp only [trace_zero, mul_zero, zero_add]
              have : s * c0 ≤ 1 := by
                rw [hs, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
              have hs1 : s ≤ 1 := by
                rw [hs, div_le_one (by linarith)]; linarith
              nlinarith
            · apply hkerL
              rw [map_sub, hfU, cs_frob_gram_trace, cs_expand_quad, hBMB]
              have e2 : trace (B * M * Cᵀ) = q := by rw [← hC]
              have e3 : trace (C * M * Bᵀ) = q := by
                rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hMs,
                  ← Matrix.mul_assoc, ← hC]
              rw [e2, e3]
              have : 2 * s * q ≠ 0 := by positivity
              rw [ht]
              field_simp
              ring
          have cb_frob_add : ∀ {n : ℕ} (A A' M : Matrix (Fin n) (Fin n) ℝ), frob (A + A') M = frob A M + frob A' M := by
            intro n A A' M
            unfold frob; simp [add_mul, Finset.sum_add_distrib]
          have cb_frob_smul : ∀ {n : ℕ} (c : ℝ) (A M : Matrix (Fin n) (Fin n) ℝ), frob (c • A) M = c * frob A M := by
            intro n c A M
            unfold frob; simp [mul_assoc, Finset.mul_sum]
          have cb_Qstar_add : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (A A' : Matrix (Fin n) (Fin n) ℝ), Qstar Q (A + A') = Qstar Q A + Qstar Q A' := by
            intro n m Q A A'
            funext i; simp [Qstar, cb_frob_add]
          have cb_Qstar_smul : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ), Qstar Q (c • A) = c • Qstar Q A := by
            intro n m Q c A
            funext i; simp [Qstar, cb_frob_smul]
          have cb_frob_transpose : ∀ {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm), frob Aᵀ M = frob A M := by
            intro n A M hM
            unfold frob; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            simp only [transpose_apply]; rw [hM.apply]
          have cb_frob_trace : ∀ {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ), frob A M = trace (Aᵀ * M) := by
            intro n A M
            simp only [frob, trace, diag, mul_apply, transpose_apply]; rw [Finset.sum_comm]
          have cb_Qstar_transpose : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ i, (Q i).IsSymm) (A : Matrix (Fin n) (Fin n) ℝ), Qstar Q Aᵀ = Qstar Q A := by
            intro n m Q hQ A
            funext i; simp [Qstar, cb_frob_transpose _ _ (hQ i)]
          have cb_frob_BX : ∀ {n : ℕ} (Q0 B X : Matrix (Fin n) (Fin n) ℝ) (hQ0 : Q0.IsSymm) (h : Q0 * Bᵀ = 0), frob (Bᵀ * X) Q0 = 0 := by
            intro n Q0 B X hQ0 h
            have hBQ : B * Q0 = 0 := by
              have := congrArg transpose h
              rw [transpose_mul, transpose_transpose, hQ0.eq, transpose_zero] at this
              exact this
            rw [cb_frob_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc, hBQ, Matrix.mul_zero,
              trace_zero]
          have cb_frob_XB : ∀ {n : ℕ} (Q0 B X : Matrix (Fin n) (Fin n) ℝ) (hQ0 : Q0.IsSymm) (h : Q0 * Bᵀ = 0), frob (X * B) Q0 = 0 := by
            intro n Q0 B X hQ0 h
            rw [← cb_frob_transpose _ _ hQ0, transpose_mul]; exact cb_frob_BX Q0 B _ hQ0 h
          have cb_frob_psd_nonneg : ∀ {n : ℕ} (V Q0 : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) (hQ0 : Q0.PosSemidef), 0 ≤ frob V Q0 := by
            intro n V Q0 hV hQ0
            obtain ⟨C, rfl⟩ := psd_factor V hV
            exact frob_gram_nonneg Q0 C hQ0
          have cb_psd_closed : ∀ {n : ℕ}, IsClosed {V : Matrix (Fin n) (Fin n) ℝ | V.PosSemidef} := by
            intro n
            have : {V : Matrix (Fin n) (Fin n) ℝ | V.PosSemidef} =
                (⋂ i : Fin n, ⋂ j : Fin n, {V | V j i = V i j}) ∩ ⋂ x : Fin n → ℝ, {V | 0 ≤ x ⬝ᵥ V *ᵥ x} := by
              ext V
              simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
              rw [posSemidef_iff_dotProduct_mulVec]
              constructor
              · rintro ⟨h1, h2⟩
                refine ⟨fun i j => ?_, fun x => by simpa using h2 x⟩
                have := h1.apply i j
                simpa using this
              · rintro ⟨h1, h2⟩
                refine ⟨?_, fun x => by simpa using h2 x⟩
                ext i j; simp [h1]
            rw [this]
            refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
              (isClosed_iInter fun x => ?_)
            · exact isClosed_eq (by fun_prop) (by fun_prop)
            · exact isClosed_le continuous_const
                (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
          have cb_entry_bound : ∀ {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) (i j : Fin n), |V i j| ≤ trace V := by
            intro n V hV i j
            have hd : ∀ k, 0 ≤ V k k := fun k => hV.diag_nonneg
            have hsym : V j i = V i j := by have := hV.1.apply i j; simpa using this
            have hq : ∀ c : ℝ, 0 ≤ V i i + 2 * c * V i j + c ^ 2 * V j j := by
              intro c
              have := hV.dotProduct_mulVec_nonneg (Pi.single i 1 + c • Pi.single j 1)
              simp [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct,
                dotProduct_smul, hsym] at this
              nlinarith [this]
            by_cases hij : i = j
            · subst hij
              rw [abs_of_nonneg (hd i)]
              exact Finset.single_le_sum (f := fun k => V k k) (fun k _ => hd k) (Finset.mem_univ i)
            · have h2 : V i i + V j j ≤ trace V := by
                have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => V k k)
                  (Finset.subset_univ {i, j}) (fun k _ _ => hd k)
                rw [Finset.sum_pair hij] at this
                exact this
              have h1 := hq 1
              have h3 := hq (-1)
              rw [abs_le]; constructor <;> nlinarith [hd i, hd j]
          have cb_compact : ∀ {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℝ)) (R : ℝ) (hS : IsClosed S) (h : ∀ V ∈ S, V.PosSemidef ∧ trace V ≤ R), IsCompact S := by
            intro n S R hS h
            have hbox : IsCompact {V : Matrix (Fin n) (Fin n) ℝ | ∀ i ∈ (Set.univ : Set (Fin n)),
                V i ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-R) R)} := by
              have := isCompact_univ_pi (fun _ : Fin n => isCompact_univ_pi
                (fun _ : Fin n => isCompact_Icc (a := -R) (b := R)))
              change IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ
                fun _ : Fin n => Set.Icc (-R) R : Set (Fin n → Fin n → ℝ)) at this
              exact this
            refine IsCompact.of_isClosed_subset hbox hS ?_
            intro V hV i _ j _
            simp only [Set.mem_Icc]
            have := cb_entry_bound V (h V hV).1 i j
            have h2 := (h V hV).2
            constructor <;> linarith [neg_abs_le (V i j), le_abs_self (V i j)]
          have cb_frob_cont : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), Continuous (fun V : Matrix (Fin n) (Fin n) ℝ => frob V M) := by
            intro n M
            unfold frob; fun_prop
          have cb_Qstar_cont : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ), Continuous (Qstar Q) := by
            intro n m Q
            exact continuous_pi fun i => cb_frob_cont (Q i)
          have cb_ker_lt : ∀ {n : ℕ} (B V : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) (hBV : B * V = 0) (hV0 : V ≠ 0), LinearMap.ker (Matrix.toLin' (Bᵀ * B + V)) < LinearMap.ker (Matrix.toLin' (Bᵀ * B)) := by
            intro n B V hV hBV hV0
            have hBB : (Bᵀ * B).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self B
            have hVt : Vᵀ = V := (show V.IsSymm by simpa using hV.1).eq
            refine lt_of_le_of_ne ?_ ?_
            · intro v hv
              simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
              have h0 : star v ⬝ᵥ ((Bᵀ * B + V) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
              rw [add_mulVec, dotProduct_add] at h0
              have a1 := hBB.dotProduct_mulVec_nonneg v
              have a2 := hV.dotProduct_mulVec_nonneg v
              exact (hBB.dotProduct_mulVec_zero_iff v).1 (by linarith)
            · intro heq
              obtain ⟨w, hw⟩ : ∃ w, V *ᵥ w ≠ 0 := by
                by_contra hc; simp only [not_exists, ne_eq, not_not] at hc
                apply hV0; ext i j
                have := congrFun (hc (Pi.single j 1)) i
                simpa [mulVec_single_one] using this
              have hBVw : B *ᵥ (V *ᵥ w) = 0 := by rw [mulVec_mulVec, hBV, zero_mulVec]
              have hmem : V *ᵥ w ∈ LinearMap.ker (Matrix.toLin' (Bᵀ * B)) := by
                simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
                rw [← mulVec_mulVec, hBVw, mulVec_zero]
              rw [← heq] at hmem
              simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hmem
              rw [add_mulVec, ← mulVec_mulVec, hBVw, mulVec_zero, zero_add] at hmem
              apply hw
              have : (V *ᵥ w) ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ (V *ᵥ (V *ᵥ w)) := by
                rw [dotProduct_mulVec w V, ← hVt, vecMul_transpose, hVt]
              rw [hmem, dotProduct_zero] at this
              exact dotProduct_self_eq_zero.1 this
          have caseB : ∀ {n m : ℕ} (Q0 : Matrix (Fin n) (Fin n) ℝ) (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (hQ0 : Q0.IsSymm) (hQ : ∀ i, (Q i).IsSymm) (hQ0p : Q0.PosSemidef) (L : Submodule ℝ (Fin m → ℝ)) (B : Matrix (Fin n) (Fin n) ℝ) (hE0 : frob (Bᵀ * B) Q0 = 0) (hEL : Qstar Q (Bᵀ * B) ∈ L) (hmin : ∀ E' : Matrix (Fin n) (Fin n) ℝ, E'.PosSemidef → frob E' Q0 = 0 → Qstar Q E' ∈ L →
                Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Bᵀ * B))) ≤
                  Module.finrank ℝ (LinearMap.ker (Matrix.toLin' E'))) (hB : ∀ K : Matrix (Fin n) (Fin n) ℝ, Qstar Q (Bᵀ * K) ∈ L) (y : Fin m → ℝ) (hy : y ∈ polar (feasibleSet Q0 Q)), ∃ U : Matrix (Fin n) (Fin n) ℝ, U.PosSemidef ∧ frob U Q0 ≤ 1 ∧ y - Qstar Q U ∈ L := by
            intro n m Q0 Q hQ0 hQ hQ0p L B hE0 hEL hmin hB y hy
            classical
            have hQ0B : Q0 * Bᵀ = 0 := frob_gram_zero Q0 B hQ0p hE0
            obtain ⟨P, Z, hPt, hBP, hPZ⟩ := proj_exists B
            have hdec : ∀ U : Matrix (Fin n) (Fin n) ℝ,
                U = P * U * P + Bᵀ * (Z * U) + (P * U * Zᵀ) * B := by
              intro U
              have h1 : Bᵀ * Z = 1 - P := hPZ.symm
              have h2 : Zᵀ * B = 1 - P := by
                have : Zᵀ * B = (Bᵀ * Z)ᵀ := by rw [transpose_mul, transpose_transpose]
                rw [this, h1, transpose_sub, transpose_one, hPt]
              have e1 : Bᵀ * (Z * U) = (1 - P) * U := by rw [← Matrix.mul_assoc, h1]
              have e2 : P * U * Zᵀ * B = P * U * (1 - P) := by rw [Matrix.mul_assoc, h2]
              rw [e1, e2]; simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
            have hLX : ∀ X : Matrix (Fin n) (Fin n) ℝ, Qstar Q (X * B) ∈ L := by
              intro X; rw [← cb_Qstar_transpose Q hQ, transpose_mul]; exact hB _
            let C : Set (Matrix (Fin n) (Fin n) ℝ) := {U | U.PosSemidef ∧ B * U = 0 ∧ frob U Q0 ≤ 1}
            let K : Set (Fin m → ℝ) := {z | ∃ U ∈ C, ∃ l ∈ L, z = Qstar Q U + l}
            have hKpolar : algPolar Q0 Q ⊆ K := by
              rintro z ⟨U, hU, hU1, rfl⟩
              have hPU : (P * U * P).PosSemidef := by
                have := hU.conjTranspose_mul_mul_same P
                rwa [conjTranspose_eq_transpose_of_trivial, hPt] at this
              refine ⟨P * U * P, ⟨hPU, ?_, ?_⟩, Qstar Q (Bᵀ * (Z * U)) + Qstar Q ((P * U * Zᵀ) * B),
                L.add_mem (hB _) (hLX _), ?_⟩
              · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBP, Matrix.zero_mul, Matrix.zero_mul]
              · have := hdec U
                rw [this, cb_frob_add, cb_frob_add, cb_frob_BX Q0 B _ hQ0 hQ0B,
                  cb_frob_XB Q0 B _ hQ0 hQ0B] at hU1
                simpa using hU1
              · conv_lhs => rw [hdec U]
                rw [cb_Qstar_add, cb_Qstar_add, add_assoc]
            have hKconv : Convex ℝ K := by
              rintro z1 ⟨U1, ⟨hU1, hBU1, hf1⟩, l1, hl1, rfl⟩ z2 ⟨U2, ⟨hU2, hBU2, hf2⟩, l2, hl2, rfl⟩
                a b ha hb hab
              refine ⟨a • U1 + b • U2, ⟨(hU1.smul ha).add (hU2.smul hb), ?_, ?_⟩, a • l1 + b • l2,
                L.add_mem (L.smul_mem a hl1) (L.smul_mem b hl2), ?_⟩
              · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hBU1, hBU2, smul_zero, smul_zero,
                  add_zero]
              · rw [cb_frob_add, cb_frob_smul, cb_frob_smul]; nlinarith
              · rw [cb_Qstar_add, cb_Qstar_smul, cb_Qstar_smul]; simp only [smul_add]; abel
            obtain ⟨L', hL'⟩ := Submodule.exists_isCompl L
            let π := L'.projection L hL'.symm
            have hπ : ∀ v, π v = 0 ↔ v ∈ L := fun v => Submodule.projection_apply_eq_zero_iff _
            have hπc : Continuous π := LinearMap.continuous_of_finiteDimensional π
            let φ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun V => frob V Q0 + ‖π (Qstar Q V)‖
            have hφc : Continuous φ := (cb_frob_cont Q0).add ((hπc.comp (cb_Qstar_cont Q)).norm)
            let S1 : Set (Matrix (Fin n) (Fin n) ℝ) := {V | V.PosSemidef ∧ B * V = 0 ∧ trace V = 1}
            have hS1cl : IsClosed S1 :=
              cb_psd_closed.inter ((isClosed_eq (continuous_const.matrix_mul continuous_id)
                continuous_const).inter (isClosed_eq continuous_id.matrix_trace continuous_const))
            have hS1c : IsCompact S1 := cb_compact S1 1 hS1cl (fun V hV => ⟨hV.1, hV.2.2.le⟩)
            have hBB : (Bᵀ * B).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self B
            have hpos : ∀ V ∈ S1, 0 < φ V := by
              rintro V ⟨hV, hBV, htr⟩
              by_contra hle
              rw [not_lt] at hle
              have hf0 := cb_frob_psd_nonneg V Q0 hV hQ0p
              have hn0 := norm_nonneg (π (Qstar Q V))
              have hfz : frob V Q0 = 0 := by simp only [φ] at hle; linarith
              have hnz : π (Qstar Q V) = 0 := by rw [← norm_eq_zero]; simp only [φ] at hle; linarith
              have hV0 : V ≠ 0 := by rintro rfl; simp at htr
              have hlt := cb_ker_lt B V hV hBV hV0
              have := hmin (Bᵀ * B + V) (hBB.add hV) (by rw [cb_frob_add, hE0, hfz]; simp)
                (by rw [cb_Qstar_add]; exact L.add_mem hEL ((hπ _).1 hnz))
              exact absurd this (not_le.2 (Submodule.finrank_lt_finrank_of_lt hlt))
            obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ V ∈ S1, δ ≤ φ V := by
              rcases S1.eq_empty_or_nonempty with h | h
              · exact ⟨1, one_pos, by simp [h]⟩
              · obtain ⟨V0, hV0, hmin0⟩ := hS1c.exists_isMinOn h hφc.continuousOn
                exact ⟨φ V0, hpos V0 hV0, fun V hV => hmin0 hV⟩
            have hhom : ∀ U : Matrix (Fin n) (Fin n) ℝ, U.PosSemidef → B * U = 0 →
                δ * trace U ≤ φ U := by
              intro U hU hBU
              have ht := hU.trace_nonneg
              rcases ht.lt_or_eq with ht | ht
              · have hmem : (trace U)⁻¹ • U ∈ S1 := ⟨hU.smul (inv_nonneg.2 ht.le),
                  by rw [Matrix.mul_smul, hBU, smul_zero],
                  by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']⟩
                have h1 := hδle _ hmem
                have hφs : φ ((trace U)⁻¹ • U) = (trace U)⁻¹ * φ U := by
                  simp only [φ, cb_frob_smul, cb_Qstar_smul, map_smul, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (inv_pos.2 ht)]
                  ring
                rw [hφs] at h1
                have h2 := mul_le_mul_of_nonneg_left h1 ht.le
                rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h2
                linarith
              · rw [← ht, mul_zero]; exact add_nonneg (cb_frob_psd_nonneg U Q0 hU hQ0p) (norm_nonneg _)
            have hKcl : IsClosed K := by
              rw [← closure_subset_iff_isClosed]
              intro z hz
              let CR : Set (Matrix (Fin n) (Fin n) ℝ) :=
                {U | U.PosSemidef ∧ B * U = 0 ∧ frob U Q0 ≤ 1 ∧ trace U ≤ (2 + ‖π z‖) / δ}
              have hCRcl : IsClosed CR :=
                cb_psd_closed.inter ((isClosed_eq (continuous_const.matrix_mul continuous_id)
                  continuous_const).inter ((isClosed_le (cb_frob_cont Q0) continuous_const).inter
                    (isClosed_le continuous_id.matrix_trace continuous_const)))
              have hCRc : IsCompact CR := cb_compact CR _ hCRcl (fun V hV => ⟨hV.1, hV.2.2.2⟩)
              have hKR : IsClosed (Set.image2 (· + ·) (Qstar Q '' CR) (L : Set (Fin m → ℝ))) :=
                IsClosed.add_left_of_isCompact (Submodule.closed_of_finiteDimensional L)
                  (hCRc.image (cb_Qstar_cont Q))
              let O : Set (Fin m → ℝ) := {w | ‖π w‖ < ‖π z‖ + 1}
              have hO : IsOpen O := isOpen_lt hπc.norm continuous_const
              have hzO : z ∈ O := by simp [O]
              have hsub : O ∩ K ⊆ Set.image2 (· + ·) (Qstar Q '' CR) (L : Set (Fin m → ℝ)) := by
                rintro w ⟨hwO, U, ⟨hU, hBU, hf⟩, l, hl, rfl⟩
                refine Set.mem_image2_of_mem ⟨U, ⟨hU, hBU, hf, ?_⟩, rfl⟩ hl
                have h1 := hhom U hU hBU
                have h2 : π (Qstar Q U + l) = π (Qstar Q U) := by rw [map_add, (hπ l).2 hl, add_zero]
                simp only [O, Set.mem_setOf_eq, h2] at hwO
                rw [le_div_iff₀ hδ]; simp only [φ] at h1; nlinarith
              have h3 := hO.inter_closure ⟨hzO, hz⟩
              have hz' := closure_minimal hsub hKR h3
              obtain ⟨g, ⟨U, hU, rfl⟩, l, hl, rfl⟩ := hz'
              exact ⟨U, ⟨hU.1, hU.2.1, hU.2.2.1⟩, l, hl, rfl⟩
            have hyK := sep Q0 Q hQ0 hQ hQ0p K hKconv hKcl hKpolar y hy
            obtain ⟨U, ⟨hU, hBU, hf⟩, l, hl, rfl⟩ := hyK
            exact ⟨U, hU, hf, by simpa using hl⟩
          have frob_eq_trace : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ), frob A B = trace (Bᵀ * A) := by
            intro n A B
            simp only [frob, trace, diag, mul_apply, transpose_apply]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
          have qstar_add : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ), Qstar Q (A + B) = Qstar Q A + Qstar Q B := by
            intro n m Q A B
            funext i; simp [Qstar, frob, add_mul, Finset.sum_add_distrib]
          have qstar_smul : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ), Qstar Q (c • A) = c • Qstar Q A := by
            intro n m Q c A
            funext i; simp [Qstar, frob, mul_assoc, Finset.mul_sum]
          have dot_qstar : ∀ {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ), x ⬝ᵥ Qstar Q A = frob A (Qhat Q x) := by
            intro n m Q A x
            simp only [dotProduct, Qstar, frob, Qhat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
          have hQaff0 : Qaff Q0 Q 0 = Q0 := by simp [Qaff, Qhat]
          have hQ0p : Q0.PosSemidef := by
            have := h0; simp only [feasibleSet, Set.mem_setOf_eq, hQaff0] at this; exact this
          have hW0 : ∀ j (W : Matrix (Fin n) (Fin n) ℝ), W ∈ Wset Q0 Q j → frob Q0 W = 0 := by
            intro j W hW
            have h := seq_kill Q0 Q hQ0 hQ 0 h0 j W hW
            rw [hQaff0] at h
            rw [frob_eq_trace, ← frob_eq_trace, show frob Q0 W = frob W Q0 by
              simp only [frob]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _]
            rw [frob_eq_trace, hQ0.eq, h, trace_zero]
          have hmono : ∀ j k', j ≤ k' → Wset Q0 Q j ⊆ Wset Q0 Q k' := by
            intro j k' hjk
            induction k', hjk using Nat.le_induction with
            | base => exact le_rfl
            | succ k' _ ih => exact fun W hW => wset_mono Q0 Q k' W (ih hW)
          apply Set.Subset.antisymm
          · -- main direction
            have main : ∀ d : ℕ, ∀ (L : Submodule ℝ (Fin m → ℝ)) (j : ℕ), m - Module.finrank ℝ L = d →
                (∀ l ∈ L, ∃ W ∈ Wset Q0 Q j, Qstar Q W = l) → j ≤ Module.finrank ℝ L →
                Module.finrank ℝ L ≤ m - 1 → ∀ y ∈ polar (feasibleSet Q0 Q),
                ∃ U W : Matrix (Fin n) (Fin n) ℝ,
                  W ∈ Wset Q0 Q (m - 1) ∧ U.PosSemidef ∧ frob U Q0 ≤ 1 ∧ Qstar Q (U + W) = y := by
              intro d
              induction d using Nat.strong_induction_on with
              | _ d ih =>
              intro L j hd hLS hjL hLm y hy
              have finish : ∀ U : Matrix (Fin n) (Fin n) ℝ, U.PosSemidef → frob U Q0 ≤ 1 →
                  y - Qstar Q U ∈ L → ∃ U W : Matrix (Fin n) (Fin n) ℝ,
                  W ∈ Wset Q0 Q (m - 1) ∧ U.PosSemidef ∧ frob U Q0 ≤ 1 ∧ Qstar Q (U + W) = y := by
                intro U hU hU1 hl
                obtain ⟨W, hW, hWe⟩ := hLS _ hl
                refine ⟨U, W, hmono j (m - 1) (hjL.trans hLm) hW, hU, hU1, ?_⟩
                rw [qstar_add, hWe]; abel
              have hex : ∃ r, ∃ E : Matrix (Fin n) (Fin n) ℝ, E.PosSemidef ∧ frob E Q0 = 0 ∧
                  Qstar Q E ∈ L ∧ Module.finrank ℝ (LinearMap.ker (Matrix.toLin' E)) = r :=
                ⟨_, 0, PosSemidef.zero, by simp [frob], by
                  have : Qstar Q 0 = 0 := by funext i; simp [Qstar, frob]
                  rw [this]; exact L.zero_mem, rfl⟩
              classical
              obtain ⟨E, hE, hE0, hEL, hEr⟩ := Nat.find_spec hex
              have hmin : ∀ E' : Matrix (Fin n) (Fin n) ℝ, E'.PosSemidef → frob E' Q0 = 0 →
                  Qstar Q E' ∈ L → Module.finrank ℝ (LinearMap.ker (Matrix.toLin' E)) ≤
                    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' E')) := by
                intro E' h1 h2 h3; rw [hEr]; exact Nat.find_min' hex ⟨E', h1, h2, h3, rfl⟩
              obtain ⟨B, rfl⟩ := psd_factor E hE
              by_cases hB : ∀ K : Matrix (Fin n) (Fin n) ℝ, Qstar Q (Bᵀ * K) ∈ L
              · obtain ⟨U, hU, hU1, hl⟩ := caseB Q0 Q hQ0 hQ hQ0p L B hE0 hEL hmin hB y hy
                exact finish U hU hU1 hl
              push_neg at hB
              obtain ⟨K, hK⟩ := hB
              by_cases hlast : Module.finrank ℝ L + 1 = m
              · obtain ⟨U, hU, hU1, hl⟩ := terminal Q0 Q hQ0 hQ hQ0p L hlast B hE0 hEL K hK y
                exact finish U hU hU1 hl
              set r0 := Qstar Q (Bᵀ * K) with hr0
              set L' := L ⊔ Submodule.span ℝ {r0} with hL'
              have hlt : L < L' := by
                refine lt_of_le_of_ne le_sup_left fun h => hK ?_
                rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self r0)
              have h1 : Module.finrank ℝ L < Module.finrank ℝ L' := Submodule.finrank_lt_finrank_of_lt hlt
              have h2 : Module.finrank ℝ L' ≤ Module.finrank ℝ L + 1 := by
                refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
                have := finrank_span_le_card (R := ℝ) ({r0} : Set (Fin m → ℝ))
                simp only [Set.toFinset_singleton, Finset.card_singleton] at this; omega
              have h3 : Module.finrank ℝ L' ≤ m := by
                have := (Submodule.finrank_le L' : Module.finrank ℝ L' ≤ Module.finrank ℝ (Fin m → ℝ)); simpa using this
              have hEW : ∃ W' ∈ Wset Q0 Q j, Qstar Q W' = Qstar Q (Bᵀ * B) := hLS _ hEL
              obtain ⟨W', hW'j, hW'e⟩ := hEW
              refine ih (m - Module.finrank ℝ L') (by omega) L' (j + 1) rfl ?_ (by omega) (by omega) y hy
              intro v hv
              obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
              obtain ⟨W1, hW1, hW1e⟩ := hLS a ha
              refine ⟨W1 + Bᵀ * (c • K), wset_add Q0 Q (j + 1) _ _ (wset_mono Q0 Q j W1 hW1)
                (wset_step Q0 Q j B hE0 W' hW'j (hW0 j W' hW'j) hW'e.symm (c • K)), ?_⟩
              rw [qstar_add, hW1e, Matrix.mul_smul, qstar_smul]
            intro y hy
            obtain ⟨U, W, hW, hU, hU1, he⟩ := main m ⊥ 0 (by simp) (by
              intro l hl
              rw [Submodule.mem_bot] at hl
              exact ⟨0, wset_zero Q0 Q 0, by subst hl; funext i; simp [Qstar, frob]⟩) (by simp) (by simp) y hy
            exact ⟨U, W, hmono (m - 1) k hk hW, hU, hU1, he⟩
          · rintro y ⟨U, W, hW, hU, hU1, rfl⟩ x hx
            rw [dot_qstar]
            have hQx : Qhat Q x = Q0 - Qaff Q0 Q x := by simp [Qaff]
            have hkill := seq_kill Q0 Q hQ0 hQ x hx k W hW
            have hQaS : (Qaff Q0 Q x).IsSymm := by
              have : (Qaff Q0 Q x).PosSemidef := hx
              exact this.1
            have hWx : frob W (Qaff Q0 Q x) = 0 := by
              rw [frob_eq_trace, hQaS.eq, hkill, trace_zero]
            have hWQ0 : frob W Q0 = 0 := by
              rw [frob_eq_trace, hQ0.eq]
              have h := seq_kill Q0 Q hQ0 hQ 0 h0 k W hW
              rw [hQaff0] at h; rw [h, trace_zero]
            obtain ⟨B, rfl⟩ := psd_factor U hU
            have hnn := frob_gram_nonneg (Qaff Q0 Q x) B hx
            have lin : frob (Bᵀ * B + W) (Qhat Q x) = frob (Bᵀ * B) Q0 + frob W Q0
                - frob (Bᵀ * B) (Qaff Q0 Q x) - frob W (Qaff Q0 Q x) := by
              rw [hQx]; simp only [frob, Matrix.add_apply, Matrix.sub_apply]
              simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [lin, hWx, hWQ0]; linarith
