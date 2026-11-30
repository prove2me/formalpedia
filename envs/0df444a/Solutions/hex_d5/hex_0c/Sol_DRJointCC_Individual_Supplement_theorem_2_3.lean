-- Prove2me | solution 1 for DRJointCC.Individual.Supplement.theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:58:59.419236+00:00
-- url     : https://prove2.me/submissions/83978f41-ef63-4070-aeb8-7dd08fcb709c

import Mathlib
import Definitions.hex_1b.hex_b9.Def_DRJointCC_Individual_Moments

open MeasureTheory
open scoped ENNReal

open DRJointCC
open DRJointCC.Individual
set_option maxHeartbeats 0

/-- Theorem 2.3, p. 11, with the SDPs given in its proof (pp. 12–13).
(i) For a concave piecewise affine loss `L(ξ) = min_{i=1,…,l} {a_i + b_iᵀξ}` (`l ≥ 1`), the
worst-case CVaR `sup_{ℙ ∈ 𝒫} ℙ-CVaR_ε(L(ξ̃))` equals the optimal value of SDP (23):
`inf β + (1/ε)⟨Ω, M⟩` over `β ∈ ℝ`, `M ∈ 𝕊^{k+1}`, `λ ∈ ℝ^l` with `M ≽ 0`, `λ ∈ Δ` and
`M − [[0, Σ_i (λ_i/2) b_i], [Σ_i (λ_i/2) b_iᵀ, Σ_i λ_i a_i − β]] ≽ 0`.
(ii) For a quadratic loss `L(ξ) = ξᵀQξ + qᵀξ + q⁰` with `Q ∈ 𝕊^k`, it equals the optimal value
of the SDP following (25): `inf β + (1/ε)⟨Ω, M⟩` over `M ≽ 0`, `β ∈ ℝ` with
`M − [[Q, ½q], [½qᵀ, q⁰ − β]] ≽ 0`.
Both optimal values are extended-real infima (`+∞` when infeasible). -/
theorem solution {k : ℕ} (μ : Fin k → ℝ) (Sig : Matrix (Fin k) (Fin k) ℝ)
    (hSig : Sig.PosDef) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (∀ (l : ℕ), 0 < l → ∀ (a : Fin l → ℝ) (b : Fin l → Fin k → ℝ),
      DRJointCC.Individual.wcCVaR ε μ Sig (fun ξ => ⨅ i : Fin l, (a i + b i ⬝ᵥ ξ)) =
        ⨅ (β : ℝ) (M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (lam : Fin l → ℝ)
          (_ : M.PosSemidef ∧ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
            (M - ConvexOptimization.symQuadBlock 0 (∑ i, (lam i / 2) • b i)
              (∑ i, lam i * a i - β)).PosSemidef),
          ((β + ε⁻¹ * DRJointCC.Individual.frob (DRJointCC.Individual.momentMatrix μ Sig) M : ℝ) :
            EReal)) ∧
    (∀ (Q : Matrix (Fin k) (Fin k) ℝ) (q : Fin k → ℝ) (q0 : ℝ), Q.IsSymm →
      DRJointCC.Individual.wcCVaR ε μ Sig (fun ξ => ξ ⬝ᵥ Q.mulVec ξ + q ⬝ᵥ ξ + q0) =
        ⨅ (β : ℝ) (M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ)
          (_ : M.PosSemidef ∧
            (M - ConvexOptimization.symQuadBlock Q ((1 / 2 : ℝ) • q) (q0 - β)).PosSemidef),
          ((β + ε⁻¹ * DRJointCC.Individual.frob (DRJointCC.Individual.momentMatrix μ Sig) M : ℝ) :
            EReal)) := by
              all_goals
              classical
              have hpair : ∀ P ∈ DRJointCC.Individual.ambiguitySet μ Sig, ∀ p q : Fin k ⊕ Unit,
                  Integrable (fun ξ => DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q) P ∧
                  ∫ ξ, DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q ∂P =
                    DRJointCC.Individual.momentMatrix μ Sig p q := by
                intro P hP p q
                obtain ⟨⟨hprob, hL2⟩, hmean, hcov⟩ := hP
                have hint : ∀ i, Integrable (fun ξ : Fin k → ℝ => ξ i) P :=
                  fun i => (hL2 i).integrable (by norm_num)
                have hmul : ∀ i j, Integrable (fun ξ : Fin k → ℝ => ξ i * ξ j) P :=
                  fun i j => (hL2 i).integrable_mul (hL2 j)
                have hm : ∀ i, ∫ ξ, ξ i ∂P = μ i := fun i => congrFun hmean i
                rcases p with i | u <;> rcases q with j | v
                · refine ⟨by simpa [DRJointCC.Individual.lift] using hmul i j, ?_⟩
                  have hc : ∫ ξ, (ξ i - μ i) * (ξ j - μ j) ∂P = Sig i j := by
                    have := congrFun (congrFun hcov i) j
                    simpa [MomentDRO.Conf.covMat, MomentDRO.Conf.secondMomentAbout, hmean] using this
                  have hexp : (fun ξ : Fin k → ℝ => ξ i * ξ j) = fun ξ =>
                      ((ξ i - μ i) * (ξ j - μ j) + μ j * ξ i) + (μ i * ξ j - μ i * μ j) := by
                    funext ξ; ring
                  have hi1 : Integrable (fun ξ : Fin k → ℝ => (ξ i - μ i) * (ξ j - μ j)) P := by
                    have : (fun ξ : Fin k → ℝ => (ξ i - μ i) * (ξ j - μ j)) = fun ξ =>
                      (ξ i * ξ j - μ j * ξ i) - (μ i * ξ j - μ i * μ j) := by funext ξ; ring
                    rw [this]
                    exact ((hmul i j).sub ((hint i).const_mul _)).sub
                      (((hint j).const_mul _).sub (integrable_const _))
                  simp only [DRJointCC.Individual.lift, Sum.elim_inl]
                  rw [hexp]
                  have e1 : ∫ ξ : Fin k → ℝ, ((ξ i - μ i) * (ξ j - μ j) + μ j * ξ i) + (μ i * ξ j - μ i * μ j) ∂P
                      = ∫ ξ : Fin k → ℝ, ((ξ i - μ i) * (ξ j - μ j) + μ j * ξ i) ∂P
                        + ∫ ξ : Fin k → ℝ, (μ i * ξ j - μ i * μ j) ∂P :=
                    integral_add (hi1.add ((hint i).const_mul _)) (((hint j).const_mul _).sub (integrable_const _))
                  have e2 : ∫ ξ : Fin k → ℝ, ((ξ i - μ i) * (ξ j - μ j) + μ j * ξ i) ∂P
                      = ∫ ξ : Fin k → ℝ, (ξ i - μ i) * (ξ j - μ j) ∂P + ∫ ξ : Fin k → ℝ, μ j * ξ i ∂P :=
                    integral_add hi1 ((hint i).const_mul _)
                  have e3 : ∫ ξ : Fin k → ℝ, (μ i * ξ j - μ i * μ j) ∂P
                      = ∫ ξ : Fin k → ℝ, μ i * ξ j ∂P - ∫ ξ : Fin k → ℝ, μ i * μ j ∂P :=
                    integral_sub ((hint j).const_mul _) (integrable_const _)
                  rw [e1, e2, e3, integral_const_mul, integral_const_mul, hc, hm, hm, integral_const]
                  simp [DRJointCC.Individual.momentMatrix, ConvexOptimization.symQuadBlock,
                    Matrix.vecMulVec, Matrix.fromBlocks]
                  ring
                · refine ⟨by simpa [DRJointCC.Individual.lift] using hint i, ?_⟩
                  simp [DRJointCC.Individual.lift, DRJointCC.Individual.momentMatrix,
                    ConvexOptimization.symQuadBlock, hm, Matrix.fromBlocks]
                · refine ⟨by simpa [DRJointCC.Individual.lift] using hint j, ?_⟩
                  simp [DRJointCC.Individual.lift, DRJointCC.Individual.momentMatrix,
                    ConvexOptimization.symQuadBlock, hm, Matrix.fromBlocks]
                · refine ⟨by simp [DRJointCC.Individual.lift], ?_⟩
                  simp [DRJointCC.Individual.lift, DRJointCC.Individual.momentMatrix,
                    ConvexOptimization.symQuadBlock, Matrix.fromBlocks]
              have hquad : ∀ P ∈ ambiguitySet μ Sig, ∀ M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ,
                  M.IsHermitian → Integrable (fun ξ => liftQuad M ξ) P ∧
                  ∫ ξ, liftQuad M ξ ∂P = frob (momentMatrix μ Sig) M := by
                intro P hP M hM
                have hform : (fun ξ => liftQuad M ξ) = fun ξ => ∑ p, ∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q) := by
                  funext ξ
                  simp only [liftQuad, dotProduct, Matrix.mulVec, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
                have hI : Integrable (fun ξ => ∑ p, ∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q)) P :=
                  integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
                    (hpair P hP p q).1.const_mul _
                refine ⟨hform ▸ hI, ?_⟩
                have h1 : ∫ ξ, (∑ p, ∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q)) ∂P =
                    ∑ p, ∫ ξ, (∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q)) ∂P :=
                  integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ =>
                    (hpair P hP p q).1.const_mul _)
                rw [hform, h1]
                unfold frob
                rw [Matrix.trace]
                simp only [Matrix.diag, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun p _ => ?_
                have h2 : ∫ ξ, (∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q)) ∂P =
                    ∑ q, ∫ ξ, M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q) ∂P :=
                  integral_finsetSum _ (fun q _ => (hpair P hP p q).1.const_mul _)
                rw [h2]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [integral_const_mul, (hpair P hP p q).2]
                have hs : M q p = M p q := by simpa using (hM.apply p q)
                rw [hs, mul_comm]
              have key : ∀ (L : (Fin k → ℝ) → ℝ) (β : ℝ) (M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ),
                  M.PosSemidef → (∀ ξ, L ξ - β ≤ liftQuad M ξ) →
                  wcCVaR ε μ Sig L ≤ ((β + ε⁻¹ * frob (momentMatrix μ Sig) M : ℝ) : EReal) := by
                intro L β M hM hdom
                unfold wcCVaR
                refine iSup₂_le fun P hP => ?_
                obtain ⟨hI, hE⟩ := hquad P hP M hM.isHermitian
                have hnn : ∀ ξ, 0 ≤ liftQuad M ξ := fun ξ => by
                  have := hM.dotProduct_mulVec_nonneg (DRJointCC.Individual.lift ξ)
                  simpa [liftQuad] using this
                have hlint : ∫⁻ ξ, ENNReal.ofReal (L ξ - β) ∂P ≤
                    ENNReal.ofReal (frob (momentMatrix μ Sig) M) := by
                  rw [← hE, ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn)]
                  exact lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hdom ξ)
                have hF0 : 0 ≤ frob (momentMatrix μ Sig) M := hE ▸ integral_nonneg hnn
                have hXne : ∫⁻ ξ, ENNReal.ofReal (L ξ - β) ∂P ≠ ⊤ :=
                  ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint
                have hXle : (∫⁻ ξ, ENNReal.ofReal (L ξ - β) ∂P).toReal ≤ frob (momentMatrix μ Sig) M :=
                  ENNReal.toReal_le_of_le_ofReal hF0 hlint
                unfold cvar
                refine (iInf_le _ β).trans ?_
                rw [← EReal.coe_ennreal_toReal hXne, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
                have : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
                nlinarith
              have hblk : ∀ (F : Matrix (Fin k) (Fin k) ℝ) (g : Fin k → ℝ) (h : ℝ) (ξ : Fin k → ℝ),
                  liftQuad (ConvexOptimization.symQuadBlock F g h) ξ = ξ ⬝ᵥ F.mulVec ξ + 2 * (g ⬝ᵥ ξ) + h := by
                intro F g h ξ
                simp [liftQuad, ConvexOptimization.symQuadBlock, DRJointCC.Individual.lift, dotProduct,
                  Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                have : ∑ i, 2 * (g i * ξ i) = ∑ i, ξ i * g i + ∑ i, g i * ξ i := by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
                linarith
              have hdomPSD : ∀ M B : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, (M - B).PosSemidef →
                  ∀ ξ, liftQuad B ξ ≤ liftQuad M ξ := by
                intro M B h ξ
                have := h.dotProduct_mulVec_nonneg (DRJointCC.Individual.lift ξ)
                simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at this
                simp only [liftQuad]
                linarith
              have hcvarLB : ∀ (L : (Fin k → ℝ) → ℝ) (P P1 : Measure (Fin k → ℝ)), IsProbabilityMeasure P1 →
                  ENNReal.ofReal ε • P1 ≤ P → Integrable L P1 →
                  ((∫ ξ, L ξ ∂P1 : ℝ) : EReal) ≤ cvar ε P L := by
                intro L P P1 hP1 hle hL
                unfold cvar
                refine le_iInf fun β => ?_
                set X := ∫⁻ ξ, ENNReal.ofReal (L ξ - β) ∂P with hXdef
                have h1 : ENNReal.ofReal ε * ∫⁻ ξ, ENNReal.ofReal (L ξ - β) ∂P1 ≤ X := by
                  rw [← smul_eq_mul, ← lintegral_smul_measure]; exact lintegral_mono' hle le_rfl
                have h2 : ENNReal.ofReal (∫ ξ, (L ξ - β) ∂P1) ≤ ∫⁻ ξ, ENNReal.ofReal (L ξ - β) ∂P1 :=
                  by
                    have hI := hL.sub (integrable_const β)
                    have hpos : Integrable (fun ξ => max (L ξ - β) 0) P1 := hI.pos_part
                    have e1 : ∫⁻ ξ, ENNReal.ofReal (L ξ - β) ∂P1 = ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P1 := by
                      congr 1; funext ξ; rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le)]
                    rw [e1, ← ofReal_integral_eq_lintegral_ofReal hpos (Filter.Eventually.of_forall fun ξ => le_max_right _ _)]
                    exact ENNReal.ofReal_le_ofReal (integral_mono hI hpos fun ξ => le_max_left _ _)
                by_cases hX : X = ⊤
                · rw [hX]
                  have : ((ε⁻¹ : ℝ) : EReal) * ((⊤ : ℝ≥0∞) : EReal) = ⊤ := by
                    rw [EReal.coe_ennreal_top]
                    exact EReal.mul_top_of_pos (by exact_mod_cast inv_pos.2 hε)
                  rw [this, EReal.coe_add_top]; exact le_top
                · rw [← EReal.coe_ennreal_toReal hX, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
                  have h3 : ε * (∫ ξ, L ξ ∂P1 - β) ≤ X.toReal := by
                    have := (mul_le_mul_right h2 (ENNReal.ofReal ε)).trans h1
                    rw [← ENNReal.ofReal_mul hε.le, integral_sub hL (integrable_const β), integral_const] at this
                    simp only [probReal_univ, smul_eq_mul, one_mul] at this
                    exact (ENNReal.ofReal_le_iff_le_toReal hX).1 this
                  have h4 : ε⁻¹ * (ε * (∫ ξ, L ξ ∂P1 - β)) = ∫ ξ, L ξ ∂P1 - β := by field_simp
                  nlinarith [mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hε.le)]
              have hmem : ∀ P : Measure (Fin k → ℝ), MomentDRO.Conf.HasSecondMoments P →
                  (∀ p q, ∫ ξ, DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q ∂P =
                    momentMatrix μ Sig p q) → P ∈ ambiguitySet μ Sig := by
                intro P hP hW
                obtain ⟨hprob, hL2⟩ := hP
                have hint : ∀ i, Integrable (fun ξ : Fin k → ℝ => ξ i) P :=
                  fun i => (hL2 i).integrable (by norm_num)
                have hmul : ∀ i j, Integrable (fun ξ : Fin k → ℝ => ξ i * ξ j) P :=
                  fun i j => (hL2 i).integrable_mul (hL2 j)
                have hm : ∀ i, ∫ ξ, ξ i ∂P = μ i := fun i => by
                  have := hW (Sum.inl i) (Sum.inr ())
                  simpa [DRJointCC.Individual.lift, momentMatrix, ConvexOptimization.symQuadBlock,
                    Matrix.fromBlocks] using this
                have hmean : MomentDRO.Conf.meanVec P = μ := funext hm
                refine ⟨⟨hprob, hL2⟩, hmean, ?_⟩
                ext i j
                simp only [MomentDRO.Conf.covMat, MomentDRO.Conf.secondMomentAbout, hmean, Matrix.of_apply]
                have hij : ∫ ξ, ξ i * ξ j ∂P = Sig i j + μ i * μ j := by
                  have := hW (Sum.inl i) (Sum.inl j)
                  simpa [DRJointCC.Individual.lift, momentMatrix, ConvexOptimization.symQuadBlock,
                    Matrix.fromBlocks, Matrix.vecMulVec] using this
                have hexp : (fun ξ : Fin k → ℝ => (ξ i - μ i) * (ξ j - μ j)) = fun ξ =>
                    (ξ i * ξ j - μ j * ξ i) - (μ i * ξ j - μ i * μ j) := by funext ξ; ring
                rw [hexp]
                have e1 : ∫ ξ : Fin k → ℝ, (ξ i * ξ j - μ j * ξ i) - (μ i * ξ j - μ i * μ j) ∂P =
                    ∫ ξ : Fin k → ℝ, (ξ i * ξ j - μ j * ξ i) ∂P - ∫ ξ : Fin k → ℝ, (μ i * ξ j - μ i * μ j) ∂P :=
                  integral_sub ((hmul i j).sub ((hint i).const_mul _))
                    (((hint j).const_mul _).sub (integrable_const _))
                have e2 : ∫ ξ : Fin k → ℝ, (ξ i * ξ j - μ j * ξ i) ∂P =
                    ∫ ξ : Fin k → ℝ, ξ i * ξ j ∂P - ∫ ξ : Fin k → ℝ, μ j * ξ i ∂P :=
                  integral_sub (hmul i j) ((hint i).const_mul _)
                have e3 : ∫ ξ : Fin k → ℝ, (μ i * ξ j - μ i * μ j) ∂P =
                    ∫ ξ : Fin k → ℝ, μ i * ξ j ∂P - ∫ ξ : Fin k → ℝ, μ i * μ j ∂P :=
                  integral_sub ((hint j).const_mul _) (integrable_const _)
                rw [e1, e2, e3, integral_const_mul, integral_const_mul, hij, hm, hm, integral_const]
                simp
                ring
              have hliftInt : ∀ P : Measure (Fin k → ℝ), MomentDRO.Conf.HasSecondMoments P → ∀ p q,
                  Integrable (fun ξ => DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q) P := by
                intro P hP p q
                obtain ⟨hprob, hL2⟩ := hP
                have hint : ∀ i, Integrable (fun ξ : Fin k → ℝ => ξ i) P :=
                  fun i => (hL2 i).integrable (by norm_num)
                rcases p with i | u <;> rcases q with j | v
                · exact (hL2 i).integrable_mul (hL2 j)
                · simpa [DRJointCC.Individual.lift] using hint i
                · simpa [DRJointCC.Individual.lift] using hint j
                · simp [DRJointCC.Individual.lift]
              have hdist : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, W.PosSemidef →
                  W (Sum.inr ()) (Sum.inr ()) = 1 → ∃ P : Measure (Fin k → ℝ),
                    MomentDRO.Conf.HasSecondMoments P ∧ ∀ p q,
                      ∫ ξ, DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q ∂P = W p q := by
                classical
                intro W hW hWn
                have hschur : (W - Matrix.vecMulVec (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())))
                          (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())))).PosSemidef := by
                  have hWs : ∀ p q, W q p = W p q := fun p q => by
                    have := hW.isHermitian.apply p q; simpa using this
                  set z := DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())) with hz
                  have hzW : ∀ p, z p = W p (Sum.inr ()) := by
                    intro p; rcases p with j | u
                    · rfl
                    · simp [hz, DRJointCC.Individual.lift, hWn]
                  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
                    (hW.isHermitian.sub (by simpa using (Matrix.posSemidef_vecMulVec_self_star z).isHermitian))
                    fun v => ?_
                  set s := z ⬝ᵥ v with hs
                  set e : Fin k ⊕ Unit → ℝ := Pi.single (Sum.inr ()) 1 with he
                  have h1 : e ⬝ᵥ W.mulVec v = s := by
                    simp only [he, hs, dotProduct, Matrix.mulVec, Pi.single_apply]
                    simp [hzW, hWs]
                  have h2 : v ⬝ᵥ W.mulVec e = s := by
                    simp only [he, hs, dotProduct, Matrix.mulVec, Pi.single_apply]
                    simp [hzW, mul_comm]
                  have h3 : e ⬝ᵥ W.mulVec e = 1 := by simp [he, dotProduct, Matrix.mulVec, Pi.single_apply, hWn]
                  have h4 : v ⬝ᵥ (Matrix.vecMulVec z z).mulVec v = s * s := by
                    simp only [hs, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
                  have h5 := hW.dotProduct_mulVec_nonneg (v - s • e)
                  simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
                    dotProduct_smul, smul_dotProduct, smul_eq_mul, h1, h2, h3] at h5
                  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, h4]
                  nlinarith
                let z := DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ()))
                let C := W - Matrix.vecMulVec z z
                have hC : C.PosSemidef := hschur
                letI := Matrix.instPartialOrder (n := Fin k ⊕ Unit) (𝕜 := ℝ)
                letI := Matrix.instIsOrderedAddMonoid (n := Fin k ⊕ Unit) (𝕜 := ℝ)
                letI := Matrix.instStarOrderedRing (n := Fin k ⊕ Unit) (𝕜 := ℝ)
                letI := Matrix.instNonnegSpectrumClass (n := Fin k ⊕ Unit) (𝕜 := ℝ)
                obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hC.nonneg
                have hBij : ∀ p q, ∑ j, B j p * B j q = C p q := by
                  intro p q
                  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply] using
                    (congrFun (congrFun hB p) q).symm
                have hB0 : ∀ j, B j (Sum.inr ()) = 0 := by
                  have he : ∑ j, B j (Sum.inr ()) * B j (Sum.inr ()) = 0 := by
                    rw [hBij]; simp [C, z, DRJointCC.Individual.lift, Matrix.vecMulVec_apply, hWn]
                  intro j
                  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (B j (Sum.inr ())))).1 he j (Finset.mem_univ _)
                  exact mul_self_eq_zero.1 hh
                let N : ℝ := Fintype.card (Fin k ⊕ Unit)
                have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := Fin k ⊕ Unit))
                let r : ℝ := Real.sqrt N
                have hr : r * r = N := Real.mul_self_sqrt hN.le
                let xp : (Fin k ⊕ Unit) → (Fin k → ℝ) := fun j i => z (Sum.inl i) + r * B j (Sum.inl i)
                let xm : (Fin k ⊕ Unit) → (Fin k → ℝ) := fun j i => z (Sum.inl i) - r * B j (Sum.inl i)
                have hlp : ∀ j p, DRJointCC.Individual.lift (xp j) p = z p + r * B j p := by
                  intro j p; rcases p with i | u
                  · rfl
                  · cases u; simp [z, DRJointCC.Individual.lift, hB0]
                have hlm : ∀ j p, DRJointCC.Individual.lift (xm j) p = z p - r * B j p := by
                  intro j p; rcases p with i | u
                  · rfl
                  · cases u; simp [z, DRJointCC.Individual.lift, hB0]
                let c : ℝ := (2 * N)⁻¹
                have hc : 0 ≤ c := by dsimp [c]; positivity
                let P : Measure (Fin k → ℝ) := ENNReal.ofReal c • ∑ j, (Measure.dirac (xp j) + Measure.dirac (xm j))
                have hall : ∀ f : (Fin k → ℝ) → ℝ, Integrable f P := by
                  intro f
                  apply Integrable.smul_measure (μ := ∑ j, (Measure.dirac (xp j) + Measure.dirac (xm j))) _ ENNReal.ofReal_ne_top
                  exact integrable_finsetSum_measure.2 fun j _ =>
                    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
                have hInt : ∀ f : (Fin k → ℝ) → ℝ,
                    ∫ ξ, f ξ ∂P = c * ∑ j, (f (xp j) + f (xm j)) := by
                  intro f
                  rw [integral_smul_measure, ENNReal.toReal_ofReal hc,
                    integral_finsetSum_measure (fun j _ =>
                      (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
                    integral_dirac, integral_dirac]
                have hprob : IsProbabilityMeasure P := by
                  constructor
                  have hm : P Set.univ = ENNReal.ofReal c * (Fintype.card (Fin k ⊕ Unit) * (2 : ℝ≥0∞)) := by
                    simp only [P, Measure.smul_apply, Measure.finsetSum_apply, Measure.add_apply,
                      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, one_add_one_eq_two,
                      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  rw [hm]
                  have he : (Fintype.card (Fin k ⊕ Unit) : ℝ≥0∞) * 2 = ENNReal.ofReal (N * 2) := by
                    rw [ENNReal.ofReal_mul hN.le]
                    change (Fintype.card (Fin k ⊕ Unit) : ℝ≥0∞) * 2 =
                      ENNReal.ofReal (Fintype.card (Fin k ⊕ Unit)) * ENNReal.ofReal 2
                    rw [ENNReal.ofReal_natCast]; norm_num
                  rw [he, ← ENNReal.ofReal_mul hc]
                  have he' : c * (N * 2) = 1 := by dsimp [c]; field_simp
                  rw [he']; simp
                refine ⟨P, ⟨hprob, fun i => ?_⟩, fun p q => ?_⟩
                · rw [memLp_two_iff_integrable_sq ((continuous_apply i).aestronglyMeasurable)]
                  exact hall _
                · rw [hInt]
                  have he : ∀ j, DRJointCC.Individual.lift (xp j) p * DRJointCC.Individual.lift (xp j) q +
                      DRJointCC.Individual.lift (xm j) p * DRJointCC.Individual.lift (xm j) q =
                      2 * (z p * z q) + 2 * N * (B j p * B j q) := by
                    intro j; rw [hlp, hlp, hlm, hlm]
                    linear_combination 2 * (B j p * B j q) * hr
                  simp_rw [he]
                  have hs : (∑ j, 2 * N * (B j p * B j q)) = 2 * N * C p q := by
                    rw [← Finset.mul_sum, hBij]
                  rw [Finset.sum_add_distrib, hs]
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  change c * (N * (2 * (z p * z q)) + 2 * N * C p q) = W p q
                  dsimp [C, c]
                  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
                  field_simp [hN.ne']
                  <;> ring
              have hmix : ∀ (W1 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (P1 : Measure (Fin k → ℝ)),
                  MomentDRO.Conf.HasSecondMoments P1 → (∀ p q,
                      ∫ ξ, DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q ∂P1 = W1 p q) →
                  (momentMatrix μ Sig - ε • W1).PosSemidef →
                  ∃ P ∈ ambiguitySet μ Sig, ENNReal.ofReal ε • P1 ≤ P := by
                intro W1 P1 hP1 hm1 hW2
                have h1e : 0 < 1 - ε := by linarith
                have hc1 : W1 (Sum.inr ()) (Sum.inr ()) = 1 := by
                  rw [← hm1]; haveI := hP1.1; simp [DRJointCC.Individual.lift]
                obtain ⟨P2, hP2, hm2⟩ := hdist ((1 - ε)⁻¹ • (momentMatrix μ Sig - ε • W1))
                  (hW2.smul (inv_nonneg.2 h1e.le)) (by
                    simp [momentMatrix, ConvexOptimization.symQuadBlock, Matrix.fromBlocks, hc1]
                    field_simp)
                refine ⟨ENNReal.ofReal ε • P1 + ENNReal.ofReal (1 - ε) • P2, ?_,
                  Measure.le_add_right le_rfl⟩
                have hp1 := hP1.1
                have hp2 := hP2.1
                have hSM : MomentDRO.Conf.HasSecondMoments
                    (ENNReal.ofReal ε • P1 + ENNReal.ofReal (1 - ε) • P2) := by
                  refine ⟨⟨?_⟩, fun i => ?_⟩
                  swap
                  · have hae : ∀ ν : Measure (Fin k → ℝ), AEStronglyMeasurable (fun ξ : Fin k → ℝ => ξ i) ν :=
                      fun ν => (continuous_apply i).aestronglyMeasurable
                    rw [memLp_two_iff_integrable_sq (hae _)]
                    exact (((memLp_two_iff_integrable_sq (hae _)).1 (hP1.2 i)).smul_measure
                      ENNReal.ofReal_ne_top).add_measure
                      (((memLp_two_iff_integrable_sq (hae _)).1 (hP2.2 i)).smul_measure ENNReal.ofReal_ne_top)
                  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
                  rw [← ENNReal.ofReal_add hε.le h1e.le]
                  simp
                refine hmem _ hSM fun p q => ?_
                rw [integral_add_measure ((hliftInt P1 hP1 p q).smul_measure ENNReal.ofReal_ne_top)
                  ((hliftInt P2 hP2 p q).smul_measure ENNReal.ofReal_ne_top),
                  integral_smul_measure, integral_smul_measure, hm1, hm2,
                  ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal h1e.le]
                simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
                field_simp
                ring
              have hquadW : ∀ (P : Measure (Fin k → ℝ)) (W M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ),
                  MomentDRO.Conf.HasSecondMoments P → W.IsHermitian → (∀ p q,
                      ∫ ξ, DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q ∂P = W p q) →
                  Integrable (fun ξ => liftQuad M ξ) P ∧ ∫ ξ, liftQuad M ξ ∂P = frob W M := by
                intro P W M hP hW hm
                have hform : (fun ξ => liftQuad M ξ) = fun ξ => ∑ p, ∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q) := by
                  funext ξ
                  simp only [liftQuad, dotProduct, Matrix.mulVec, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
                have hI : Integrable (fun ξ => ∑ p, ∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q)) P :=
                  integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
                    (hliftInt P hP p q).const_mul _
                refine ⟨hform ▸ hI, ?_⟩
                have h1 : ∫ ξ, (∑ p, ∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q)) ∂P =
                    ∑ p, ∫ ξ, (∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q)) ∂P :=
                  integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ =>
                    (hliftInt P hP p q).const_mul _)
                rw [hform, h1]
                unfold frob
                rw [Matrix.trace_mul_comm, Matrix.trace]
                simp only [Matrix.diag, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun p _ => ?_
                have h2 : ∫ ξ, (∑ q,
                    M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q)) ∂P =
                    ∑ q, ∫ ξ, M p q * (DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q) ∂P :=
                  integral_finsetSum _ (fun q _ => (hliftInt P hP p q).const_mul _)
                rw [h2]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [integral_const_mul, hm p q]
                have hs : W q p = W p q := by simpa using (hW.apply p q)
                rw [hs]
              have hSDgen : ∀ (Ω : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ), Ω.IsHermitian →
                  (∃ c > 0, ∀ H : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, (∀ p q, |H p q| ≤ c) →
                    ∀ v, 0 ≤ v ⬝ᵥ (Ω + H).mulVec v) →
                  Ω (Sum.inr ()) (Sum.inr ()) = 1 →
                  ∀ (l : ℕ) (B : Fin l → Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ),
                  (∀ i, (B i).IsHermitian) → ∀ (d : ℝ),
                  (∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, W.PosSemidef →
                    W (Sum.inr ()) (Sum.inr ()) = 1 → (Ω - ε • W).PosSemidef → ∃ i, frob W (B i) ≤ d) →
                  ∃ (β : ℝ) (M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (lam : Fin l → ℝ),
                    M.PosSemidef ∧ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
                    (M - (∑ i, lam i • B i - β • Matrix.single (Sum.inr ()) (Sum.inr ()) (1 : ℝ))).PosSemidef ∧
                    β + ε⁻¹ * frob Ω M ≤ d := by
                intro Ω hΩh hΩc hΩn l B hB d hd
                let C : Set (Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) :=
                  {x | (∀ v, 0 ≤ v ⬝ᵥ x.1.mulVec v) ∧ (∀ i, 0 ≤ x.2.1 i) ∧ d ≤ x.2.2}
                let A : Set (Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) :=
                  {x | ∃ (W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (t : ℝ), W.PosSemidef ∧
                    W (Sum.inr ()) (Sum.inr ()) = 1 ∧ x = (Ω - ε • W, fun i => frob W (B i) - t, t)}
                have hfrobL : ∀ (W1 W2 X : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (a b : ℝ),
                    frob (a • W1 + b • W2) X = a * frob W1 X + b * frob W2 X := by
                  intro W1 W2 X a b
                  simp [frob, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]
                have hCconv : Convex ℝ C := by
                  intro x hx y hy a b ha hb hab
                  refine ⟨fun v => ?_, fun i => ?_, ?_⟩
                  · have h1 := hx.1 v; have h2 := hy.1 v
                    simp only [Prod.fst_add, Prod.smul_fst, Matrix.add_mulVec, Matrix.smul_mulVec,
                      dotProduct_add, dotProduct_smul, smul_eq_mul]
                    positivity
                  · have h1 := hx.2.1 i; have h2 := hy.2.1 i
                    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
                      Pi.smul_apply, smul_eq_mul]
                    positivity
                  · have h1 := hx.2.2; have h2 := hy.2.2
                    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                    have e : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
                    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
                have hAconv : Convex ℝ A := by
                  rintro x ⟨W1, t1, hW1, hn1, rfl⟩ y ⟨W2, t2, hW2, hn2, rfl⟩ a b ha hb hab
                  refine ⟨a • W1 + b • W2, a * t1 + b * t2, (hW1.smul ha).add (hW2.smul hb), ?_, ?_⟩
                  · simp [hn1, hn2, hab]
                  · ext
                    · simp only [Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply,
                        Matrix.sub_apply, smul_eq_mul]
                      have : a + b = 1 := hab
                      linear_combination (Ω _ _) * this
                    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
                        Pi.smul_apply, smul_eq_mul, hfrobL]
                      ring
                    · simp
                obtain ⟨c, hc, hcH⟩ := hΩc
                have hΩpsd : Ω.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hΩh fun v => by
                  simpa using hcH 0 (fun p q => by simp [hc.le]) v
                have hx0 : ((Ω, fun _ => (1 : ℝ), d + 1) :
                    Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) ∈ interior C := by
                  let U : Set (Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) :=
                    (⋂ p, ⋂ q, {x | |x.1 p q - Ω p q| < c}) ∩ (⋂ i, {x | 0 < x.2.1 i}) ∩ {x | d < x.2.2}
                  have hUo : IsOpen U := by
                    refine ((isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => ?_).inter
                      (isOpen_iInter_of_finite fun i => ?_)).inter ?_
                    · exact isOpen_lt (by fun_prop) continuous_const
                    · exact isOpen_lt continuous_const (by fun_prop)
                    · exact isOpen_lt continuous_const (by fun_prop)
                  refine mem_interior.2 ⟨U, ?_, hUo, ?_⟩
                  · rintro x ⟨⟨h1, h2⟩, h3⟩
                    simp only [Set.mem_iInter, Set.mem_setOf_eq] at h1 h2 h3
                    refine ⟨fun v => ?_, fun i => (h2 i).le, h3.le⟩
                    have := hcH (x.1 - Ω) (fun p q => (h1 p q).le.trans' (le_of_eq (by simp))) v
                    simpa using this
                  · refine ⟨⟨?_, ?_⟩, ?_⟩
                    · simp only [Set.mem_iInter, Set.mem_setOf_eq]; intro p q; simpa using hc
                    · simp only [Set.mem_iInter, Set.mem_setOf_eq]; intro i; norm_num
                    · simp
                have hdisj : Disjoint (interior C) A := by
                  refine Set.disjoint_left.2 fun x hxi hxA => ?_
                  obtain ⟨W, t, hW, hWn, rfl⟩ := hxA
                  have hnhds : C ∈ nhds ((Ω - ε • W, fun i => frob W (B i) - t, t) :
                      Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) :=
                    mem_interior_iff_mem_nhds.1 hxi
                  let g : ℝ → Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ := fun r =>
                    (Ω - ε • W, fun i => frob W (B i) - t - r, t - r)
                  have hg : Filter.Tendsto g (nhds 0) (nhds (Ω - ε • W, fun i => frob W (B i) - t, t)) := by
                    have hc : Continuous g := by fun_prop
                    simpa [g] using hc.tendsto 0
                  obtain ⟨δ, hδ, hδC⟩ := Metric.eventually_nhds_iff.1 (hg hnhds)
                  have hm : g (δ / 2) ∈ C := hδC (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
                  obtain ⟨hq, hu, hs⟩ := hm
                  simp only [g] at hq hu hs
                  have hpsd : (Ω - ε • W).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
                    (hΩh.sub (hW.smul hε.le).isHermitian) hq
                  obtain ⟨i, hi⟩ := hd W hW hWn hpsd
                  have := hu i
                  linarith
                obtain ⟨f, u0, hf0, hfC, hfA⟩ := geometric_hahn_banach_of_nonempty_interior hCconv hAconv hdisj
                  ⟨_, hx0⟩ ⟨_, Ω, 0, hΩpsd, hΩn, rfl⟩
                set τ := f (0, 0, 1) with hτ
                have hdec : ∀ (Z : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (u : Fin l → ℝ) (s : ℝ),
                    f (Z, u, s) = f (Z, 0, 0) + ∑ i, u i * f (0, Pi.single i 1, 0) + s * τ := by
                  intro Z u s
                  have : ((Z, u, s) : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) =
                      (Z, 0, 0) + (∑ i, u i • ((0 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ),
                        (Pi.single i (1 : ℝ) : Fin l → ℝ), (0 : ℝ)) + s • (0, 0, 1)) := by
                    ext
                    · simp [Prod.fst_sum]
                    · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
                    · simp [Prod.snd_sum]
                  rw [this, map_add, map_add, map_sum, map_smul]
                  simp only [map_smul, smul_eq_mul, hτ]
                  ring
                have hray : ∀ a b : ℝ, (∀ r : ℝ, 0 ≤ r → r * a + b ≤ u0) → a ≤ 0 := by
                  intro a b h
                  by_contra ha
                  rw [not_le] at ha
                  have := h ((|u0 - b| + 1) / a) (by positivity)
                  rw [div_mul_cancel₀ _ ha.ne'] at this
                  linarith [le_abs_self (u0 - b)]
                have hYneg : ∀ Z : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, (∀ v, 0 ≤ v ⬝ᵥ Z.mulVec v) →
                    f (Z, 0, 0) ≤ 0 := by
                  intro Z hZ
                  refine hray _ (d * τ) fun r hr => ?_
                  have hm : ((r • Z, 0, d) : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) ∈ C :=
                    ⟨fun v => by simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_nonneg hr (hZ v),
                      fun i => le_rfl, le_rfl⟩
                  have := hfC _ hm
                  rw [hdec] at this
                  have e : f (r • Z, 0, 0) = r * f (Z, 0, 0) := by
                    rw [← smul_eq_mul, ← map_smul]; simp
                  rw [e] at this
                  simpa using this
                have hlamneg : ∀ i, f (0, Pi.single i 1, 0) ≤ 0 := by
                  intro i
                  refine hray _ (d * τ) fun r hr => ?_
                  have hm : (((0 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ), r • (Pi.single i (1:ℝ) : Fin l → ℝ), d) :
                      Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) ∈ C :=
                    ⟨fun v => by simp, fun j => by
                      simp only [Pi.smul_apply, smul_eq_mul]
                      exact mul_nonneg hr (by rw [Pi.single_apply]; split_ifs <;> norm_num), le_rfl⟩
                  have := hfC _ hm
                  rw [hdec] at this
                  simp only [Pi.smul_apply, smul_eq_mul, map_zero, zero_add] at this
                  have e : ∑ j, r * (Pi.single i (1:ℝ) : Fin l → ℝ) j * f (0, Pi.single j 1, 0) =
                      r * f (0, Pi.single i 1, 0) := by
                    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
                    simp
                  have h0 : f (0, 0, 0) = 0 := map_zero f
                  rw [e] at this
                  linarith
                have hτneg : τ ≤ 0 := by
                  refine hray _ (d * τ) fun r hr => ?_
                  have hm : (((0 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ), (0 : Fin l → ℝ), d + r) :
                      Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) ∈ C :=
                    ⟨fun v => by simp, fun j => le_rfl, by linarith⟩
                  have := hfC _ hm
                  rw [hdec] at this
                  have h0 : f (0, 0, 0) = 0 := map_zero f
                  simp only [h0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at this
                  linarith
                have hdτ : d * τ ≤ u0 := by
                  have := hfC ((0 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ), (0 : Fin l → ℝ), d)
                    ⟨fun v => by simp, fun j => le_rfl, le_rfl⟩
                  rw [hdec] at this
                  have h0 : f (0, 0, 0) = 0 := map_zero f
                  simpa [h0, mul_comm] using this
                have h0 : f (0, 0, 0) = 0 := map_zero f
                have hlinY : ∀ (Z1 Z2 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (a b : ℝ),
                    f (a • Z1 + b • Z2, 0, 0) = a * f (Z1, 0, 0) + b * f (Z2, 0, 0) := by
                  intro Z1 Z2 a b
                  have : ((a • Z1 + b • Z2, 0, 0) : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ)
                      = a • (Z1, 0, 0) + b • (Z2, 0, 0) := by ext <;> simp
                  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                have hrep : ∀ Z : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ,
                    f (Z, 0, 0) = ∑ p, ∑ q, Z p q * f (Matrix.single p q (1 : ℝ), 0, 0) := by
                  intro Z
                  have e : ((Z, 0, 0) : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) =
                      ∑ p, ∑ q, Z p q • ((Matrix.single p q (1 : ℝ), 0, 0) :
                        Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin l → ℝ) × ℝ) := by
                    refine Prod.ext ?_ (Prod.ext ?_ ?_)
                    · simp only [Prod.fst_sum, Prod.smul_fst, Matrix.smul_single, smul_eq_mul, mul_one]
                      exact Matrix.matrix_eq_sum_single Z
                    · simp [Prod.snd_sum]
                    · simp [Prod.snd_sum]
                  rw [e]
                  simp only [map_sum, map_smul, smul_eq_mul]
                have hA2 : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, W.PosSemidef →
                    W (Sum.inr ()) (Sum.inr ()) = 1 → ∀ t : ℝ,
                    u0 ≤ f (Ω - ε • W, 0, 0) + ∑ i, (frob W (B i) - t) * f (0, Pi.single i 1, 0) + t * τ := by
                  intro W hW hWn t
                  have := hfA _ ⟨W, t, hW, hWn, rfl⟩
                  rwa [hdec] at this
                have hτsum : τ = ∑ i, f (0, Pi.single i 1, 0) := by
                  have key : ∀ t : ℝ, u0 ≤ f (Ω - ε • Ω, 0, 0) + ∑ i, frob Ω (B i) * f (0, Pi.single i 1, 0)
                      + t * (τ - ∑ i, f (0, Pi.single i 1, 0)) := by
                    intro t
                    have := hA2 Ω hΩpsd hΩn t
                    have e : ∑ i, (frob Ω (B i) - t) * f (0, Pi.single i 1, 0) =
                        ∑ i, frob Ω (B i) * f (0, Pi.single i 1, 0) - t * ∑ i, f (0, Pi.single i 1, 0) := by
                      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                      exact Finset.sum_congr rfl fun i _ => by ring
                    rw [e] at this
                    linarith
                  set K := f (Ω - ε • Ω, 0, 0) + ∑ i, frob Ω (B i) * f (0, Pi.single i 1, 0)
                  have h1 := hray (∑ i, f (0, Pi.single i 1, 0) - τ) (2 * u0 - K) fun r _ => by
                    have := key r; nlinarith
                  have h2 := hray (τ - ∑ i, f (0, Pi.single i 1, 0)) (2 * u0 - K) fun r _ => by
                    have := key (-r); nlinarith
                  linarith
                have hrayG : ∀ a b K : ℝ, (∀ r : ℝ, 0 ≤ r → r * a + b ≤ K) → a ≤ 0 := by
                  intro a b K h
                  by_contra ha
                  rw [not_le] at ha
                  have := h ((|K - b| + 1) / a) (by positivity)
                  rw [div_mul_cancel₀ _ ha.ne'] at this
                  linarith [le_abs_self (K - b)]
                have hA3 : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, W.PosSemidef →
                    W (Sum.inr ()) (Sum.inr ()) = 1 →
                    u0 ≤ f (Ω, 0, 0) - ε * f (W, 0, 0) + ∑ i, frob W (B i) * f (0, Pi.single i 1, 0) := by
                  intro W hW hWn
                  have := hA2 W hW hWn 0
                  have e : Ω - ε • W = (1 : ℝ) • Ω + (-ε) • W := by simp [sub_eq_add_neg]
                  rw [e, hlinY] at this
                  simpa [sub_eq_add_neg] using this
                have hΩq : ∀ v, 0 ≤ v ⬝ᵥ Ω.mulVec v := fun v => by
                  simpa using hΩpsd.dotProduct_mulVec_nonneg v
                have hτlt : τ < 0 := by
                  rcases hτneg.lt_or_eq with h | h
                  · exact h
                  exfalso
                  have hΛ0 : ∀ i, f (0, Pi.single i 1, 0) = 0 := fun i =>
                    (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hlamneg i)).1 (hτsum ▸ h) i (Finset.mem_univ _)
                  have hu0 : 0 ≤ u0 := by have := hdτ; rwa [h, mul_zero] at this
                  have hYΩ : f (Ω, 0, 0) = 0 := by
                    have h1 := hA3 Ω hΩpsd hΩn
                    simp only [hΛ0, mul_zero, Finset.sum_const_zero, add_zero] at h1
                    have h2 := hYneg Ω hΩq
                    nlinarith
                  have hsmall : ∀ H : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, (∀ p q, |H p q| ≤ c) →
                      f (H, 0, 0) = 0 := by
                    intro H hH
                    have e1 := hYneg (Ω + H) (hcH H hH)
                    have e2 := hYneg (Ω + -H) (hcH (-H) (fun p q => by simpa using hH p q))
                    have l1 : f (Ω + H, 0, 0) = f (Ω, 0, 0) + f (H, 0, 0) := by
                      have := hlinY Ω H 1 1; simpa using this
                    have l2 : f (Ω + -H, 0, 0) = f (Ω, 0, 0) - f (H, 0, 0) := by
                      have := hlinY Ω H 1 (-1); simp at this; rw [← sub_eq_add_neg] at this ⊢; rw [this]; ring
                    linarith
                  have hY0 : ∀ Z : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, f (Z, 0, 0) = 0 := by
                    intro Z
                    set S := ∑ p, ∑ q, |Z p q| + 1 with hS
                    have hS0 : 0 < S := by positivity
                    have hle : ∀ p q, |Z p q| ≤ S := fun p q => by
                      have h1 : |Z p q| ≤ ∑ q', |Z p q'| :=
                        Finset.single_le_sum (f := fun q' => |Z p q'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
                      have h2 : ∑ q', |Z p q'| ≤ ∑ p', ∑ q', |Z p' q'| :=
                        Finset.single_le_sum (f := fun p' => ∑ q', |Z p' q'|)
                          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
                      linarith
                    have := hsmall ((c / S) • Z) fun p q => by
                      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos hc hS0)]
                      calc c / S * |Z p q| ≤ c / S * S := mul_le_mul_of_nonneg_left (hle p q) (by positivity)
                        _ = c := by field_simp
                    have e : f ((c / S) • Z, 0, 0) = (c / S) * f (Z, 0, 0) := by
                      have := hlinY Z 0 (c / S) 0; simpa using this
                    rw [e] at this
                    exact (mul_eq_zero.1 this).resolve_left (div_pos hc hS0).ne'
                  apply hf0
                  refine ContinuousLinearMap.ext fun x => ?_
                  obtain ⟨Z, u, s⟩ := x
                  rw [hdec, hY0, h]
                  simp [hΛ0]
                set κ := -τ with hκdef
                have hκ : 0 < κ := by linarith
                set Λ : Fin l → ℝ := fun i => f (0, Pi.single i 1, 0) with hΛ
                set R : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ := Matrix.of fun p q =>
                  (f (Matrix.single p q (1 : ℝ), 0, 0) + f (Matrix.single q p (1 : ℝ), 0, 0)) / 2 with hR
                have hRs : ∀ p q, R q p = R p q := fun p q => by simp [hR, add_comm]
                have hYsym : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, (∀ p q, W q p = W p q) →
                    f (W, 0, 0) = ∑ p, ∑ q, W p q * R p q := by
                  intro W hW
                  have e1 : ∑ p, ∑ q, W p q * f (Matrix.single q p (1 : ℝ), 0, 0) =
                      ∑ p, ∑ q, W p q * f (Matrix.single p q (1 : ℝ), 0, 0) := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hW]
                  have e2 : ∑ p, ∑ q, W p q * R p q = (∑ p, ∑ q, W p q * f (Matrix.single p q (1 : ℝ), 0, 0) +
                      ∑ p, ∑ q, W p q * f (Matrix.single q p (1 : ℝ), 0, 0)) / 2 := by
                    rw [← Finset.sum_add_distrib, Finset.sum_div]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [← Finset.sum_add_distrib, Finset.sum_div]
                    refine Finset.sum_congr rfl fun q _ => ?_
                    simp only [hR, Matrix.of_apply]; ring
                  rw [e2, e1, hrep]; ring
                have hfrobS : ∀ W X : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, (∀ p q, X q p = X p q) →
                    frob W X = ∑ p, ∑ q, W p q * X p q := by
                  intro W X hX
                  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply]
                  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hX]
                have hqf : ∀ (v : Fin k ⊕ Unit → ℝ) (X : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ),
                    v ⬝ᵥ X.mulVec v = ∑ p, ∑ q, Matrix.vecMulVec v v p q * X p q := by
                  intro v X
                  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
                have hvvq : ∀ v : Fin k ⊕ Unit → ℝ, ∀ w, 0 ≤ w ⬝ᵥ (Matrix.vecMulVec v v).mulVec w := by
                  intro v w
                  simpa using (Matrix.posSemidef_vecMulVec_self_star v).dotProduct_mulVec_nonneg w
                have hvvpsd : ∀ v : Fin k ⊕ Unit → ℝ, (Matrix.vecMulVec v v).PosSemidef := fun v => by
                  simpa using Matrix.posSemidef_vecMulVec_self_star v
                set M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ := (-(ε / κ)) • R with hM
                have hMs : ∀ p q, M q p = M p q := fun p q => by simp [hM, hRs]
                have hMherm : M.IsHermitian := by
                  ext p q; simp [Matrix.conjTranspose_apply, hMs]
                have hfrobWM : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, (∀ p q, W q p = W p q) →
                    frob W M = -(ε / κ) * f (W, 0, 0) := by
                  intro W hW
                  rw [hfrobS W M hMs, hYsym W hW, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun q _ => ?_
                  simp [hM]; ring
                have hMpsd : M.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hMherm fun v => by
                  rw [star_trivial, hqf, ← hfrobS _ _ hMs, hfrobWM _ (fun p q => by simp [Matrix.vecMulVec_apply, mul_comm])]
                  have := hYneg _ (hvvq v)
                  have : 0 ≤ ε / κ := by positivity
                  nlinarith
                set lam : Fin l → ℝ := fun i => -Λ i / κ with hlam
                set β : ℝ := f (Ω, 0, 0) / κ + d with hβ
                set G : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ := ∑ i, lam i • B i with hG
                have hGs : ∀ p q, G q p = G p q := fun p q => by
                  simp only [hG, Matrix.sum_apply, Matrix.smul_apply]
                  exact Finset.sum_congr rfl fun i _ => by
                    have := (hB i).apply p q; simp at this; rw [this]
                have hfrobG : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ,
                    frob W G = ∑ i, lam i * frob W (B i) := by
                  intro W
                  simp [frob, hG, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul]
                have hbound : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, W.PosSemidef →
                    W (Sum.inr ()) (Sum.inr ()) = 1 → frob W G - frob W M ≤ β := by
                  intro W hW hWn
                  have hWs : ∀ p q, W q p = W p q := fun p q => by
                    have := hW.isHermitian.apply p q; simpa using this
                  have h1 := hA3 W hW hWn
                  have h2 : -(d * κ) ≤ u0 := by have := hdτ; rw [show τ = -κ by rw [hκdef]; ring] at this; linarith
                  rw [hfrobG, hfrobWM W hWs, hβ]
                  have e : ∑ i, lam i * frob W (B i) = -(∑ i, frob W (B i) * Λ i) / κ := by
                    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
                    exact Finset.sum_congr rfl fun i _ => by simp only [hlam]; ring
                  rw [e]
                  have : (-(∑ i, frob W (B i) * Λ i) / κ - -(ε / κ) * f (W, 0, 0)) * κ ≤
                      (f (Ω, 0, 0) / κ + d) * κ := by
                    field_simp
                    simp only [hΛ] at h1 ⊢
                    nlinarith
                  exact le_of_mul_le_mul_right this hκ
                refine ⟨β, M, lam, hMpsd, fun i => ?_, ?_, ?_, ?_⟩
                · simp only [hlam]
                  exact div_nonneg (by linarith [hlamneg i]) hκ.le
                · simp only [hlam]
                  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← hτsum, hκdef]
                  field_simp
                  exact div_self hτlt.ne
                · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
                  · refine Matrix.IsHermitian.ext fun p q => ?_
                    have h1 : (∑ i, lam i • B i) q p = (∑ i, lam i • B i) p q := hGs p q
                    have h2 := hMs p q
                    simp only [star_trivial, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
                    rw [h1, h2]
                    by_cases hp : (Sum.inr () : Fin k ⊕ Unit) = p <;>
                      by_cases hq : (Sum.inr () : Fin k ⊕ Unit) = q <;> simp [hp, hq]
                  · rw [star_trivial]
                    have hE : v ⬝ᵥ (Matrix.single (Sum.inr ()) (Sum.inr ()) (1 : ℝ)).mulVec v =
                        v (Sum.inr ()) * v (Sum.inr ()) := by
                      simp [dotProduct, Matrix.mulVec, Matrix.single_apply]
                    have hquad : v ⬝ᵥ (M - (G - β • Matrix.single (Sum.inr ()) (Sum.inr ()) (1 : ℝ))).mulVec v =
                        β * (v (Sum.inr ()) * v (Sum.inr ())) - (v ⬝ᵥ G.mulVec v - v ⬝ᵥ M.mulVec v) := by
                      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
                        smul_eq_mul, hE]
                      ring
                    rw [hquad]
                    have key2 : ∀ (w : Fin k ⊕ Unit → ℝ) (X : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ),
                        (∀ p q, X q p = X p q) → frob (Matrix.vecMulVec w w) X = w ⬝ᵥ X.mulVec w := by
                      intro w X hX; rw [hfrobS _ _ hX, hqf]
                    by_cases hvn : v (Sum.inr ()) = 0
                    · set e : Fin k ⊕ Unit → ℝ := Pi.single (Sum.inr ()) 1 with he
                      have hr := hrayG (v ⬝ᵥ G.mulVec v - v ⬝ᵥ M.mulVec v)
                        (e ⬝ᵥ G.mulVec e - e ⬝ᵥ M.mulVec e) β fun r hr => by
                        have hW : (Matrix.vecMulVec e e + r • Matrix.vecMulVec v v).PosSemidef :=
                          (hvvpsd e).add ((hvvpsd v).smul hr)
                        have hWn : (Matrix.vecMulVec e e + r • Matrix.vecMulVec v v) (Sum.inr ()) (Sum.inr ()) = 1 := by
                          simp [he, Matrix.vecMulVec_apply, hvn]
                        have := hbound _ hW hWn
                        have e1 : Matrix.vecMulVec e e + r • Matrix.vecMulVec v v =
                            (1 : ℝ) • Matrix.vecMulVec e e + r • Matrix.vecMulVec v v := by rw [one_smul]
                        rw [e1, hfrobL, hfrobL, key2 _ _ hGs, key2 _ _ hGs, key2 _ _ hMs, key2 _ _ hMs] at this
                        linarith
                      rw [hvn]; nlinarith
                    · set w : Fin k ⊕ Unit → ℝ := (v (Sum.inr ()))⁻¹ • v with hw
                      have h := hbound _ (hvvpsd w) (by simp [hw, Matrix.vecMulVec_apply, hvn])
                      rw [key2 _ _ hGs, key2 _ _ hMs] at h
                      have ew : ∀ X : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, w ⬝ᵥ X.mulVec w =
                          (v (Sum.inr ()) * v (Sum.inr ()))⁻¹ * (v ⬝ᵥ X.mulVec v) := by
                        intro X
                        simp only [hw, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_inv]
                        ring
                      rw [ew, ew, ← mul_sub] at h
                      have hpos : 0 < v (Sum.inr ()) * v (Sum.inr ()) := mul_self_pos.2 hvn
                      rw [inv_mul_le_iff₀ hpos] at h
                      nlinarith
                · rw [hfrobWM Ω (fun p q => by simpa using hΩh.apply p q), hβ]
                  field_simp
                  linarith
              have hΩh : (momentMatrix μ Sig).IsHermitian := by
                refine Matrix.IsHermitian.ext fun p q => ?_
                rcases p with i | u <;> rcases q with j | v
                · have := hSig.isHermitian.apply i j
                  simp only [star_trivial] at this
                  simp [momentMatrix, ConvexOptimization.symQuadBlock, Matrix.fromBlocks, Matrix.vecMulVec_apply,
                    this, mul_comm]
                all_goals simp [momentMatrix, ConvexOptimization.symQuadBlock, Matrix.fromBlocks]
              have hΩn : momentMatrix μ Sig (Sum.inr ()) (Sum.inr ()) = 1 := by
                simp [momentMatrix, ConvexOptimization.symQuadBlock, Matrix.fromBlocks]
              have hΩc : ∃ c > 0, ∀ H : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, (∀ p q, |H p q| ≤ c) →
                  ∀ v, 0 ≤ v ⬝ᵥ (momentMatrix μ Sig + H).mulVec v := by
                classical
                letI := Matrix.normedAddCommGroup (m := Fin k ⊕ Unit) (n := Fin k ⊕ Unit) (α := ℝ)
                have hpos : ∀ v : Fin k ⊕ Unit → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (momentMatrix μ Sig).mulVec v := by
                  intro v hv
                  let x : Fin k → ℝ := fun i => v (Sum.inl i)
                  have heq : v ⬝ᵥ (momentMatrix μ Sig).mulVec v =
                      x ⬝ᵥ Sig.mulVec x + (μ ⬝ᵥ x + v (Sum.inr ())) ^ 2 := by
                    have hvform : v = Sum.elim x (fun _ : Unit => v (Sum.inr ())) := by
                      funext p; rcases p with i | u
                      · rfl
                      · cases u; rfl
                    conv_lhs => rw [hvform]
                    rw [momentMatrix, ConvexOptimization.symQuadBlock]
                    erw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
                    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.vecMulVec_mulVec,
                      dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
                      Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
                      Pi.add_apply, mul_add]
                    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
                      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
                    simp only [Finset.sum_add_distrib]
                    simp only [← mul_assoc, ← Finset.sum_mul]
                    rw [show (∑ i, x i * μ i) = ∑ i, μ i * x i from
                      Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
                    ring
                  rw [heq]
                  by_cases hx : x = 0
                  · have ht : v (Sum.inr ()) ≠ 0 := by
                      intro ht; apply hv; funext p; rcases p with i | u
                      · exact congrFun hx i
                      · cases u; exact ht
                    simp only [hx, Matrix.mulVec_zero, dotProduct_zero, zero_add]
                    exact sq_pos_of_ne_zero ht
                  · have := hSig.dotProduct_mulVec_pos hx
                    simp only [star_trivial] at this
                    exact add_pos_of_pos_of_nonneg this (sq_nonneg _)
                have hc : ∀ v ∈ Metric.sphere (0 : Fin k ⊕ Unit → ℝ) 1,
                    ∀ᶠ p : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ × (Fin k ⊕ Unit → ℝ)
                      in nhds (momentMatrix μ Sig, v), 0 < p.2 ⬝ᵥ p.1.mulVec p.2 := by
                  intro v hv
                  have hvn : v ≠ 0 := by
                    intro hz
                    simpa [hz, Metric.mem_sphere] using hv
                  have hcont : Continuous (fun p : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ ×
                      (Fin k ⊕ Unit → ℝ) => p.2 ⬝ᵥ p.1.mulVec p.2) := by
                    simp only [dotProduct, Matrix.mulVec]; fun_prop
                  exact (isOpen_lt continuous_const hcont).mem_nhds (hpos v hvn)
                have hu := (isCompact_sphere (0 : Fin k ⊕ Unit → ℝ) 1).eventually_forall_of_forall_eventually
                  (x₀ := momentMatrix μ Sig) (P := fun A v => 0 < v ⬝ᵥ A.mulVec v) hc
                obtain ⟨δ, hδ, hδball⟩ := (Metric.eventually_nhds_iff (α := Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ)).1 hu
                refine ⟨δ / 2, by positivity, fun H hH v => ?_⟩
                have hnorm : ‖H‖ ≤ δ / 2 := by
                  apply (Matrix.norm_le_iff (by positivity)).2
                  intro p q
                  simpa [Real.norm_eq_abs] using hH p q
                have hb : dist (momentMatrix μ Sig + H) (momentMatrix μ Sig) < δ := by
                  simpa [dist_eq_norm] using hnorm.trans_lt (by linarith : δ / 2 < δ)
                by_cases hv : v = 0
                · simp [hv]
                let w := ‖v‖⁻¹ • v
                have hwn : w ∈ Metric.sphere (0 : Fin k ⊕ Unit → ℝ) 1 := by
                  simp [w, Metric.mem_sphere, norm_smul, norm_ne_zero_iff.2 hv]
                have hw := hδball hb w hwn
                have he : w ⬝ᵥ (momentMatrix μ Sig + H).mulVec w =
                    (‖v‖⁻¹ * ‖v‖⁻¹) * (v ⬝ᵥ (momentMatrix μ Sig + H).mulVec v) := by
                  simp only [w, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
                rw [he] at hw
                exact le_of_lt ((mul_pos_iff_of_pos_left (mul_pos (inv_pos.2 (norm_pos_iff.2 hv)) (inv_pos.2 (norm_pos_iff.2 hv)))).1 hw)
              have hΩpsd : (momentMatrix μ Sig).PosSemidef :=
                Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hΩh fun v => by
                  obtain ⟨c, hc, hcH⟩ := hΩc
                  simpa using hcH 0 (fun p q => by simp [hc.le]) v
              have hΩfeas : (momentMatrix μ Sig - ε • momentMatrix μ Sig).PosSemidef := by
                have : momentMatrix μ Sig - ε • momentMatrix μ Sig = (1 - ε) • momentMatrix μ Sig := by
                  rw [sub_smul, one_smul]
                rw [this]; exact hΩpsd.smul (by linarith)
              have hEsplit : ∀ (F : Matrix (Fin k) (Fin k) ℝ) (g : Fin k → ℝ) (h β : ℝ),
                  ConvexOptimization.symQuadBlock F g (h - β) = ConvexOptimization.symQuadBlock F g h -
                    β • Matrix.single (Sum.inr ()) (Sum.inr ()) (1 : ℝ) := by
                intro F g h β
                ext p q
                rcases p with i | u <;> rcases q with j | v <;>
                  simp [ConvexOptimization.symQuadBlock, Matrix.fromBlocks, Matrix.single_apply]
              refine ⟨fun l hl a b => le_antisymm ?_ ?_, fun Q q q0 hQ => le_antisymm ?_ ?_⟩
              · refine le_iInf fun β => le_iInf fun M => le_iInf fun lam => le_iInf fun h => ?_
                obtain ⟨hM, hlam0, hlam1, hMB⟩ := h
                refine key _ β M hM fun ξ => le_trans ?_ (hdomPSD _ _ hMB ξ)
                rw [hblk]
                have hsum : 2 * ((∑ i, (lam i / 2) • b i) ⬝ᵥ ξ) = ∑ i, lam i * (b i ⬝ᵥ ξ) := by
                  rw [sum_dotProduct, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]; ring
                have hsplit : ∑ i, lam i * (a i + b i ⬝ᵥ ξ) = ∑ i, lam i * a i + ∑ i, lam i * (b i ⬝ᵥ ξ) := by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
                have hge : ⨅ i, (a i + b i ⬝ᵥ ξ) ≤ ∑ i, lam i * (a i + b i ⬝ᵥ ξ) := by
                  calc ⨅ i, (a i + b i ⬝ᵥ ξ) = ∑ i, lam i * ⨅ j, (a j + b j ⬝ᵥ ξ) := by
                        rw [← Finset.sum_mul, hlam1, one_mul]
                    _ ≤ ∑ i, lam i * (a i + b i ⬝ᵥ ξ) := Finset.sum_le_sum fun i _ =>
                        mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) i) (hlam0 i)
                simp only [Matrix.zero_mulVec, dotProduct_zero, zero_add]
                rw [hsum]
                linarith
              · have hSD : (⨅ (β : ℝ) (M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ) (lam : Fin l → ℝ)
                      (_ : M.PosSemidef ∧ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
                        (M - ConvexOptimization.symQuadBlock 0 (∑ i, (lam i / 2) • b i)
                          (∑ i, lam i * a i - β)).PosSemidef),
                      ((β + ε⁻¹ * frob (momentMatrix μ Sig) M : ℝ) : EReal)) ≤
                    ⨆ (y : Fin k → ℝ) (_ : (momentMatrix μ Sig - ε • Matrix.vecMulVec
                        (DRJointCC.Individual.lift y) (DRJointCC.Individual.lift y)).PosSemidef),
                      ((⨅ i : Fin l, (a i + b i ⬝ᵥ y) : ℝ) : EReal) := by
                  have hschur : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, W.PosSemidef →
                      W (Sum.inr ()) (Sum.inr ()) = 1 →
                      (W - Matrix.vecMulVec (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())))
                        (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())))).PosSemidef := by
                    intro W hW hWn
                    have hWs : ∀ p q, W q p = W p q := fun p q => by
                      have := hW.isHermitian.apply p q; simpa using this
                    set z := DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())) with hz
                    have hzW : ∀ p, z p = W p (Sum.inr ()) := by
                      intro p; rcases p with j | u
                      · rfl
                      · simp [hz, DRJointCC.Individual.lift, hWn]
                    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
                      (hW.isHermitian.sub (by simpa using (Matrix.posSemidef_vecMulVec_self_star z).isHermitian))
                      fun v => ?_
                    set s := z ⬝ᵥ v with hs
                    set e : Fin k ⊕ Unit → ℝ := Pi.single (Sum.inr ()) 1 with he
                    have h1 : e ⬝ᵥ W.mulVec v = s := by
                      simp only [he, hs, dotProduct, Matrix.mulVec, Pi.single_apply]
                      simp [hzW, hWs]
                    have h2 : v ⬝ᵥ W.mulVec e = s := by
                      simp only [he, hs, dotProduct, Matrix.mulVec, Pi.single_apply]
                      simp [hzW, mul_comm]
                    have h3 : e ⬝ᵥ W.mulVec e = 1 := by simp [he, dotProduct, Matrix.mulVec, Pi.single_apply, hWn]
                    have h4 : v ⬝ᵥ (Matrix.vecMulVec z z).mulVec v = s * s := by
                      simp only [hs, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
                    have h5 := hW.dotProduct_mulVec_nonneg (v - s • e)
                    simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
                      dotProduct_smul, smul_dotProduct, smul_eq_mul, h1, h2, h3] at h5
                    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, h4]
                    nlinarith
                  set D := ⨆ (y : Fin k → ℝ) (_ : (momentMatrix μ Sig - ε • Matrix.vecMulVec
                        (DRJointCC.Individual.lift y) (DRJointCC.Individual.lift y)).PosSemidef),
                      ((⨅ i : Fin l, (a i + b i ⬝ᵥ y) : ℝ) : EReal) with hD
                  have hDle : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, W.PosSemidef →
                      W (Sum.inr ()) (Sum.inr ()) = 1 → (momentMatrix μ Sig - ε • W).PosSemidef →
                      ((⨅ i : Fin l, (a i + b i ⬝ᵥ (fun j => W (Sum.inl j) (Sum.inr ()))) : ℝ) : EReal) ≤ D := by
                    intro W h1 h2 h3
                    have hf : (momentMatrix μ Sig - ε • Matrix.vecMulVec
                        (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())))
                        (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())))).PosSemidef := by
                      have e : momentMatrix μ Sig - ε • Matrix.vecMulVec
                          (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())))
                          (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ()))) =
                          (momentMatrix μ Sig - ε • W) + ε • (W - Matrix.vecMulVec
                          (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())))
                          (DRJointCC.Individual.lift (fun j => W (Sum.inl j) (Sum.inr ())))) := by
                        rw [smul_sub]; abel
                      rw [e]; exact h3.add ((hschur W h1 h2).smul hε.le)
                    exact le_iSup₂ (f := fun (y : Fin k → ℝ) (_ : (momentMatrix μ Sig - ε • Matrix.vecMulVec
                        (DRJointCC.Individual.lift y) (DRJointCC.Individual.lift y)).PosSemidef) =>
                      ((⨅ i : Fin l, (a i + b i ⬝ᵥ y) : ℝ) : EReal)) _ hf
                  by_cases hDtop : D = ⊤
                  · rw [hDtop]; exact le_top
                  have hDbot : D ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hDle _ hΩpsd hΩn hΩfeas)
                  set d := D.toReal with hd
                  have hDd : D = (d : EReal) := (EReal.coe_toReal hDtop hDbot).symm
                  haveI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
                  set Bi : Fin l → Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ := fun i =>
                    ConvexOptimization.symQuadBlock 0 ((1 / 2 : ℝ) • b i) (a i) with hBi
                  have hBih : ∀ i, (Bi i).IsHermitian := fun i => by
                    refine Matrix.IsHermitian.ext fun p q => ?_
                    rcases p with i | u <;> rcases q with j | v <;>
                      simp [hBi, ConvexOptimization.symQuadBlock, Matrix.fromBlocks]
                  have hfrobBi : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, (∀ p q, W q p = W p q) →
                      W (Sum.inr ()) (Sum.inr ()) = 1 → ∀ i,
                      frob W (Bi i) = a i + b i ⬝ᵥ (fun j => W (Sum.inl j) (Sum.inr ())) := by
                    intro W hWs hWn i
                    have : ∀ j, W (Sum.inr ()) (Sum.inl j) = W (Sum.inl j) (Sum.inr ()) := fun j => hWs _ _
                    simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, hBi,
                      ConvexOptimization.symQuadBlock, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
                      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
                      Finset.sum_const_zero, zero_add, Finset.univ_unique, Finset.sum_singleton,
                      Pi.smul_apply, smul_eq_mul, hWn, dotProduct, this, one_mul, Matrix.fromBlocks,
                      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Matrix.zero_apply]
                    have e : ∀ u : Unit, ∑ x, W (Sum.inl x) (Sum.inr u) * (1 / 2 * b i x) =
                        1 / 2 * ∑ x, b i x * W (Sum.inl x) (Sum.inr ()) := by
                      intro u; cases u
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
                    rw [e default]
                    ring
                  obtain ⟨β, M, lam, hM, hlam0, hlam1, hMB, hval⟩ := hSDgen _ hΩh hΩc hΩn l Bi hBih d
                    fun W h1 h2 h3 => by
                      have hWs : ∀ p q, W q p = W p q := fun p q => by
                        have := h1.isHermitian.apply p q; simpa using this
                      obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite
                        (f := fun i => a i + b i ⬝ᵥ (fun j => W (Sum.inl j) (Sum.inr ())))
                      refine ⟨i, ?_⟩
                      rw [hfrobBi W hWs h2 i, hi]
                      have := hDle W h1 h2 h3; rw [hDd] at this; exact EReal.coe_le_coe_iff.1 this
                  have hmat : ∑ i, lam i • Bi i - β • Matrix.single (Sum.inr ()) (Sum.inr ()) (1 : ℝ) =
                      ConvexOptimization.symQuadBlock 0 (∑ i, (lam i / 2) • b i) (∑ i, lam i * a i - β) := by
                    rw [hEsplit]
                    congr 1
                    ext p q
                    rcases p with i | u <;> rcases q with j | v <;>
                      simp [hBi, ConvexOptimization.symQuadBlock, Matrix.fromBlocks, Matrix.sum_apply,
                        Finset.sum_apply] <;>
                      exact Finset.sum_congr rfl fun x _ => by ring
                  refine (iInf_le _ β).trans ((iInf_le _ M).trans ((iInf_le _ lam).trans
                    ((iInf_le _ ⟨hM, hlam0, hlam1, ?_⟩).trans ?_)))
                  · rw [hDd]; exact EReal.coe_le_coe_iff.2 hval
                  · rw [← hmat]; exact hMB
                refine hSD.trans (iSup₂_le fun y hy => ?_)
                have hP1 : MomentDRO.Conf.HasSecondMoments (Measure.dirac y) :=
                  ⟨inferInstance, fun i => (memLp_const (y i)).ae_eq (ae_eq_dirac (fun ξ : Fin k → ℝ => ξ i)).symm⟩
                have hm1 : ∀ p q, ∫ ξ, DRJointCC.Individual.lift ξ p * DRJointCC.Individual.lift ξ q
                    ∂(Measure.dirac y) = Matrix.vecMulVec (DRJointCC.Individual.lift y)
                      (DRJointCC.Individual.lift y) p q := fun p q => by
                  rw [integral_dirac]; rfl
                obtain ⟨P, hP, hle⟩ := hmix _ _ hP1 hm1 hy
                have hI : Integrable (fun ξ : Fin k → ℝ => ⨅ i : Fin l, (a i + b i ⬝ᵥ ξ)) (Measure.dirac y) :=
                  (integrable_const _).congr (ae_eq_dirac _).symm
                have := (hcvarLB _ P (Measure.dirac y) inferInstance hle hI).trans
                  (le_iSup₂ (f := fun P _ => cvar ε P (fun ξ : Fin k → ℝ => ⨅ i : Fin l, (a i + b i ⬝ᵥ ξ))) P hP)
                rwa [integral_dirac] at this
              · refine le_iInf fun β => le_iInf fun M => le_iInf fun h => ?_
                obtain ⟨hM, hMB⟩ := h
                refine key _ β M hM fun ξ => le_trans (le_of_eq ?_) (hdomPSD _ _ hMB ξ)
                rw [hblk, smul_dotProduct, smul_eq_mul]
                ring
              · set B0 := ConvexOptimization.symQuadBlock Q ((1 / 2 : ℝ) • q) q0 with hB0
                have hSD : (⨅ (β : ℝ) (M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ)
                      (_ : M.PosSemidef ∧
                        (M - ConvexOptimization.symQuadBlock Q ((1 / 2 : ℝ) • q) (q0 - β)).PosSemidef),
                      ((β + ε⁻¹ * frob (momentMatrix μ Sig) M : ℝ) : EReal)) ≤
                    ⨆ (W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ)
                      (_ : W.PosSemidef ∧ W (Sum.inr ()) (Sum.inr ()) = 1 ∧
                        (momentMatrix μ Sig - ε • W).PosSemidef), ((frob W B0 : ℝ) : EReal) := by
                  set D := ⨆ (W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ)
                      (_ : W.PosSemidef ∧ W (Sum.inr ()) (Sum.inr ()) = 1 ∧
                        (momentMatrix μ Sig - ε • W).PosSemidef), ((frob W B0 : ℝ) : EReal) with hD
                  have hDle : ∀ W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ, W.PosSemidef →
                      W (Sum.inr ()) (Sum.inr ()) = 1 → (momentMatrix μ Sig - ε • W).PosSemidef →
                      ((frob W B0 : ℝ) : EReal) ≤ D := fun W h1 h2 h3 =>
                    le_iSup₂ (f := fun (W : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ)
                      (_ : W.PosSemidef ∧ W (Sum.inr ()) (Sum.inr ()) = 1 ∧
                        (momentMatrix μ Sig - ε • W).PosSemidef) => ((frob W B0 : ℝ) : EReal)) W ⟨h1, h2, h3⟩
                  by_cases hDtop : D = ⊤
                  · rw [hDtop]; exact le_top
                  have hDbot : D ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hDle _ hΩpsd hΩn hΩfeas)
                  set d := D.toReal with hd
                  have hDd : D = (d : EReal) := (EReal.coe_toReal hDtop hDbot).symm
                  have hB0h : B0.IsHermitian := by
                    refine Matrix.IsHermitian.ext fun p q => ?_
                    rcases p with i | u <;> rcases q with j | v
                    · have := hQ.apply i j
                      simp [hB0, ConvexOptimization.symQuadBlock, Matrix.fromBlocks, this]
                    all_goals simp [hB0, ConvexOptimization.symQuadBlock, Matrix.fromBlocks]
                  obtain ⟨β, M, lam, hM, hlam0, hlam1, hMB, hval⟩ := hSDgen _ hΩh hΩc hΩn 1 (fun _ => B0)
                    (fun _ => hB0h) d fun W h1 h2 h3 => ⟨0, by
                      have := hDle W h1 h2 h3; rw [hDd] at this; exact EReal.coe_le_coe_iff.1 this⟩
                  have hl1 : lam 0 = 1 := by simpa using hlam1
                  refine (iInf_le _ β).trans ((iInf_le _ M).trans ((iInf_le _ ⟨hM, ?_⟩).trans ?_))
                  · rw [hDd]; exact EReal.coe_le_coe_iff.2 hval
                  · rw [hEsplit, ← hB0]
                    have e : ∑ i : Fin 1, lam i • B0 = B0 := by simp [hl1]
                    rw [e] at hMB
                    exact hMB
                refine hSD.trans (iSup₂_le fun W hW => ?_)
                obtain ⟨P1, hP1, hm1⟩ := hdist W hW.1 hW.2.1
                obtain ⟨P, hP, hle⟩ := hmix W P1 hP1 hm1 hW.2.2
                have hL : (fun ξ : Fin k → ℝ => ξ ⬝ᵥ Q.mulVec ξ + q ⬝ᵥ ξ + q0) = fun ξ => liftQuad B0 ξ := by
                  funext ξ; rw [hB0, hblk, smul_dotProduct, smul_eq_mul]; ring
                obtain ⟨hI, hE⟩ := hquadW P1 W B0 hP1 hW.1.isHermitian hm1
                rw [hL, ← hE]
                exact (hcvarLB _ P P1 hP1.1 hle hI).trans
                  (le_iSup₂ (f := fun P _ => cvar ε P (fun ξ => liftQuad B0 ξ)) P hP)
