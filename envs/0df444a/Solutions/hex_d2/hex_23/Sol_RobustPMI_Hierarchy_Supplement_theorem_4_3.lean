-- Prove2me | solution 1 for RobustPMI.Hierarchy.Supplement.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:41:55.533966+00:00
-- url     : https://prove2.me/submissions/f552739e-e039-4260-85fd-b87f2e9dec7e

import Mathlib
import Definitions.hex_e8.hex_14.Def_RobustPMI_Hierarchy_Model
import Definitions.hex_55.hex_66.Def_RobustPMI_Hierarchy_Supplement_Model

open RobustPMI
open RobustPMI.Hierarchy
open RobustPMI.Hierarchy.Supplement

open MvPolynomial Matrix Filter Topology
set_option maxHeartbeats 0

/-- Theorem 4.3 (p. 18): under Assumptions 1 and 3 (and the standing assumption of p. 2 that
(RPMIO) has an optimizer), the values of the conic programs (4.2) and (4.3) both equal `f⋆`:
`f̃ = f̂ = f⋆`. -/
theorem solution {ℓ n m q s : ℕ} (f : MvPolynomial (Fin ℓ) ℝ)
    (θ : Fin s → MvPolynomial (Fin ℓ) ℝ)
    (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ))
    (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ))
    (hP : P.IsSymm) (hG : G.IsSymm)
    (h1 : Assumption1 f θ P G) (h3 : Assumption3 θ P G)
    (hmin : ∃ y, IsGlobalMin f θ P G y) :
    ftilde f θ P G = (fstar f θ P G : EReal) ∧ fhat f θ P G = (fstar f θ P G : EReal) := by
      (
      obtain ⟨ystar, hyF, hymin⟩ := hmin
      have hbdd : BddBelow ((fun y => eval y f) '' Feasible θ P G) :=
        ⟨eval ystar f, by rintro _ ⟨y, hy, rfl⟩; exact hymin y hy⟩
      have hfs : fstar f θ P G = eval ystar f := by
        unfold fstar
        apply le_antisymm
        · exact csInf_le hbdd ⟨ystar, hyF, rfl⟩
        · exact le_csInf ⟨_, ystar, hyF, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hymin y hy)
      have hkey : ∀ (y : Fin ℓ → ℝ) (x : Fin n → ℝ) (p : MvPolynomial (Fin ℓ ⊕ Fin n) ℝ),
          eval (Sum.elim y x) p = eval y (map (eval x) (sumAlgEquiv ℝ (Fin ℓ) (Fin n) p)) := by
        intro y x p
        induction p using MvPolynomial.induction_on with
        | C a => simp [sumAlgEquiv_C_inl]
        | add p q hp hq => simp [hp, hq]
        | mul_X p c ih => cases c <;> simp [ih, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
      have hPev : ∀ (y : Fin ℓ → ℝ) (x : Fin n → ℝ) (i j : Fin m),
          eval (Sum.elim y x) (P i j) = ∑ β ∈ suppMat (Py P),
            eval y (monomial β (1 : ℝ)) * eval x (Pbeta P β i j) := by
        intro y x i j
        rw [hkey]
        have hQ : sumAlgEquiv ℝ (Fin ℓ) (Fin n) (P i j) = Py P i j := rfl
        rw [hQ]
        conv_lhs => rw [(Py P i j).as_sum]
        rw [map_sum, map_sum]
        have hsub : (Py P i j).support ⊆ suppMat (Py P) := by
          intro β hβ
          unfold suppMat
          exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hβ⟩
        rw [Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl
          intro β _
          simp [Pbeta, coeffMat, eval_monomial, mul_comm]
        · intro β _ hβ
          rw [MvPolynomial.notMem_support_iff] at hβ
          simp [hβ]
      have hHs : ∀ (v : (Fin ℓ →₀ ℕ) → ℝ) (x : Fin n → ℝ) (i j : Fin m),
          eval x (HsP v P i j) = ∑ β ∈ suppMat (Py P), v β * eval x (Pbeta P β i j) := by
        intro v x i j
        simp [HsP, Matrix.sum_apply, smul_eval]
      have hA : fhat f θ P G ≤ (fstar f θ P G : EReal) := by
        rw [hfs]
        apply sInf_le
        refine ⟨MeasureTheory.Measure.dirac ystar, ⟨inferInstance, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [MeasureTheory.Measure.dirac_apply]
          simp [hyF.1]
        · intro p
          exact MeasureTheory.integrable_dirac (by simp)
        · simp
        · intro x hx
          have hm : ∀ β, measMoments (MeasureTheory.Measure.dirac ystar) β
              = eval ystar (monomial β (1 : ℝ)) := by
            intro β; simp [measMoments, MeasureTheory.integral_dirac]
          have he : (HsP (measMoments (MeasureTheory.Measure.dirac ystar)) P).map (eval x)
              = evalP P ystar x := by
            ext i j
            simp only [Matrix.map_apply, evalP]
            rw [hHs, hPev]
            simp [hm]
          rw [he]; exact hyF.2 x hx
        · simp [MeasureTheory.integral_dirac]
      have hgrad : ∀ h : MvPolynomial (Fin ℓ) ℝ, IsSOSConvex h → ∀ y z : Fin ℓ → ℝ,
          eval y h + ∑ i, eval y (pderiv i h) * (z i - y i) ≤ eval z h := by
        intro h hh y z
        set d : Fin ℓ → ℝ := z - y with hd
        let D : MvPolynomial (Fin ℓ) ℝ → MvPolynomial (Fin ℓ) ℝ := fun p => ∑ i, C (d i) * pderiv i p
        have hder : ∀ (p : MvPolynomial (Fin ℓ) ℝ) (t : ℝ),
            HasDerivAt (fun t : ℝ => eval (y + t • d) p) (eval (y + t • d) (D p)) t := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a => intro t; simpa [D] using hasDerivAt_const t a
          | add p q hp hq =>
            intro t
            have e : (fun u : ℝ => eval (y + u • d) (p + q))
                = fun u => eval (y + u • d) p + eval (y + u • d) q := funext fun u => map_add _ _ _
            rw [e]
            exact ((hp t).add (hq t)).congr_deriv (by simp [D, mul_add, Finset.sum_add_distrib])
          | mul_X p c ih =>
            intro t
            have h2 : HasDerivAt (fun t : ℝ => y c + t * d c) (d c) t := by
              simpa using ((hasDerivAt_id t).mul_const (d c)).const_add (y c)
            have e : (fun u : ℝ => eval (y + u • d) (p * X c))
                = fun u => eval (y + u • d) p * (y c + u * d c) := funext fun u => by simp
            rw [e]
            refine ((ih t).mul h2).congr_deriv ?_
            simp [D, Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
                Finset.sum_mul]
            rw [← Finset.sum_add_distrib]
            have : ∀ x, d x * ((y c + t * d c) * eval (y + t • d) (pderiv x p))
                = d x * eval (y + t • d) (pderiv x p) * y c
                  + d x * eval (y + t • d) (pderiv x p) * (t * d c) := fun x => by ring
            simp only [this]; ring
        have hD2 : ∀ t : ℝ, 0 ≤ eval (y + t • d) (D (D h)) := by
          intro t
          obtain ⟨l, T, hT⟩ := hh
          have hH : ∀ i j, pderiv i (pderiv j h) = ∑ k, T k i * T k j := by
            intro i j
            have := congrFun (congrFun hT i) j
            simpa [hessian, Matrix.mul_apply] using this
          have : eval (y + t • d) (D (D h)) =
              ∑ k, (∑ i, d i * eval (y + t • d) (T k i)) ^ 2 := by
            simp [D, map_sum, Derivation.leibniz, hH, Finset.mul_sum, sq, Finset.sum_mul]
            conv_rhs => rw [Finset.sum_comm]
            conv_rhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun k _ => by ring
          rw [this]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
        have hmono : Monotone (fun t : ℝ => eval (y + t • d) (D h)) := by
          apply monotone_of_deriv_nonneg
          · intro t; exact (hder (D h) t).differentiableAt
          · intro t; rw [(hder (D h) t).deriv]; exact hD2 t
        obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => eval (y + t • d) h)
          (fun t => eval (y + t • d) (D h)) zero_lt_one
          (fun t _ => (hder h t).continuousAt.continuousWithinAt) (fun t _ => hder h t)
        have h0 := hmono hc.1.le
        simp only at hc' h0
        rw [hc'] at h0
        have e1 : y + (1 : ℝ) • d = z := by ext i; simp [hd]
        have e0 : y + (0 : ℝ) • d = y := by ext i; simp
        rw [e1, e0] at h0
        have : eval y (D h) = ∑ i, eval y (pderiv i h) * (z i - y i) := by
          simp [D, map_sum, hd, mul_comm]
        rw [← this]; linarith
      have hPatx : ∀ (y : Fin ℓ → ℝ) (x : Fin n → ℝ) (p : MvPolynomial (Fin ℓ ⊕ Fin n) ℝ),
          eval y (bind₁ (Sum.elim (X : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) fun i => C (x i)) p)
            = eval (Sum.elim y x) p := by
        intro y x p
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p c ih => cases c <;> simp [ih]
      have hB : (fstar f θ P G : EReal) ≤ fhat f θ P G := by
        apply le_sInf
        rintro r ⟨μ, ⟨hfin, hY, hint, hone, hPSD⟩, rfl⟩
        rw [hfs, EReal.coe_le_coe_iff]
        have hmu1 : μ.real Set.univ = 1 := by simpa using hone
        set yb : Fin ℓ → ℝ := fun i => ∫ y, y i ∂μ with hyb
        have hintX : ∀ i, MeasureTheory.Integrable (fun y : Fin ℓ → ℝ => y i) μ := fun i => by
          simpa using hint (X i)
        have hjen : ∀ h, IsSOSConvex h → eval yb h ≤ ∫ y, eval y h ∂μ := by
          intro h hh
          have hle : ∀ y, eval yb h + ∑ i, eval yb (pderiv i h) * (y i - yb i) ≤ eval y h :=
            fun y => hgrad h hh yb y
          have hi1 : ∀ i ∈ Finset.univ, MeasureTheory.Integrable
              (fun y : Fin ℓ → ℝ => eval yb (pderiv i h) * (y i - yb i)) μ :=
            fun i _ => ((hintX i).sub (MeasureTheory.integrable_const _)).const_mul _
          have hint2 : MeasureTheory.Integrable
              (fun y => eval yb h + ∑ i, eval yb (pderiv i h) * (y i - yb i)) μ :=
            (MeasureTheory.integrable_const _).add (MeasureTheory.integrable_finsetSum _ hi1)
          have := MeasureTheory.integral_mono hint2 (hint h) hle
          rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _)
            (MeasureTheory.integrable_finsetSum _ hi1), MeasureTheory.integral_finsetSum _ hi1]
            at this
          simp only [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_sub (hintX _) (MeasureTheory.integrable_const _),
            MeasureTheory.integral_const, hmu1, smul_eq_mul, one_mul] at this
          simpa [hyb] using this
        have hae : ∀ᵐ y ∂μ, y ∈ Yset θ := by
          rw [MeasureTheory.ae_iff]; exact hY
        have hθ : ∀ j, 0 ≤ eval yb (θ j) := by
          intro j
          have h0 := hjen (-θ j) (h1.2.1 j)
          have h2 : 0 ≤ ∫ y, eval y (θ j) ∂μ :=
            MeasureTheory.integral_nonneg_of_ae (hae.mono fun y hy => hy j)
          simp only [map_neg, MeasureTheory.integral_neg] at h0
          linarith
        have hPb : ∀ x ∈ Xset G, (evalP P yb x).PosSemidef := by
          intro x hx
          have hMx := (hPSD x hx).dotProduct_mulVec_nonneg
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
          · ext i j
            simp [evalP, hP.apply i j]
          · intro v
            have hsc : IsSOSConvex (quadForm (-(Patx P x)) v) := h1.2.2.1 x hx v
            have h0 := hjen _ hsc
            have hq : ∀ y, eval y (quadForm (-(Patx P x)) v)
                = -∑ i, ∑ j, v i * eval (Sum.elim y x) (P i j) * v j := by
              intro y
              simp [quadForm, Patx, hPatx, Finset.sum_neg_distrib]
            have hIij : ∀ i j, MeasureTheory.Integrable
                (fun y : Fin ℓ → ℝ => eval (Sum.elim y x) (P i j)) μ := by
              intro i j
              have := hint (Patx P x i j)
              simpa [Patx, hPatx] using this
            have hint_ij : ∀ i j, ∫ y, eval (Sum.elim y x) (P i j) ∂μ
                = eval x (HsP (measMoments μ) P i j) := by
              intro i j
              rw [hHs]
              simp_rw [hPev]
              rw [MeasureTheory.integral_finsetSum _ (fun β _ => (hint _).mul_const _)]
              simp [MeasureTheory.integral_mul_const, measMoments]
            simp_rw [hq] at h0
            rw [MeasureTheory.integral_neg, MeasureTheory.integral_finsetSum _
              (fun i _ => MeasureTheory.integrable_finsetSum _
                (fun j _ => ((hIij i j).const_mul (v i)).mul_const (v j)))] at h0
            simp_rw [MeasureTheory.integral_finsetSum _
              (fun j _ => ((hIij _ j).const_mul _).mul_const (v j)),
              MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, hint_ij] at h0
            have h3 := hMx v
            simp only [star_trivial, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum] at h3
            simp only [star_trivial, dotProduct, mulVec, evalP, Matrix.map_apply, Finset.mul_sum]
            have e1 : ∀ i j, v i * (eval (Sum.elim yb x) (P i j) * v j)
                = v i * eval (Sum.elim yb x) (P i j) * v j := fun i j => by ring
            have e2 : ∀ i j, v i * (eval x (HsP (measMoments μ) P i j) * v j)
                = v i * eval x (HsP (measMoments μ) P i j) * v j := fun i j => by ring
            simp only [e1]; simp only [e2] at h3
            linarith
        exact (hymin yb ⟨hθ, hPb⟩).trans (hjen f h1.1)
      have hC : ftilde f θ P G ≤ (fstar f θ P G : EReal) := by
        apply sSup_le
        rintro r ⟨ρ, Φ, hfe, rfl⟩
        rw [hfs, EReal.coe_le_coe_iff]
        have h0 := hfe ystar hyF.1
        -- weak duality: `𝓛_Φ(P(y⋆, ·)) ≥ 0` for a PSD matrix measure on `𝒳` and `P(y⋆, x) ⪰ 0` on `𝒳`
        have hL : 0 ≤ eval ystar (rieszP Φ.moments P) := by
          have hW : ∀ (g : Fin m → Fin m → (Fin n → ℝ) → ℝ),
              (∀ x ∈ Xset G, (Matrix.of fun i j => g i j x).PosSemidef) →
              (∀ i j, MeasureTheory.Integrable (g i j) (Φ.φ i j).totalVariation) →
              0 ≤ ∑ i, ∑ j, sIntegral (Φ.φ i j) (g i j) := by
            intro g hgm hgi
            have hX : MeasurableSet (Xset G) := h1.2.2.2.isClosed.measurableSet
            open MeasureTheory in (
            set τ : Measure (Fin n → ℝ) := ∑ i, ∑ j, (Φ.φ i j).totalVariation with hτ
            have hle : ∀ i j, (Φ.φ i j).totalVariation ≤ τ := by
              intro i j
              calc (Φ.φ i j).totalVariation ≤ ∑ j', (Φ.φ i j').totalVariation :=
                    Finset.single_le_sum (f := fun j' => (Φ.φ i j').totalVariation)
                      (fun _ _ => Measure.zero_le _) (Finset.mem_univ j)
                _ ≤ τ := Finset.single_le_sum (f := fun i' => ∑ j', (Φ.φ i' j').totalVariation)
                      (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)
            have hpac : ∀ i j, (Φ.φ i j).toJordanDecomposition.posPart ≪ τ := fun i j =>
              Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans (hle i j))
            have hnac : ∀ i j, (Φ.φ i j).toJordanDecomposition.negPart ≪ τ := fun i j =>
              Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans (hle i j))
            set H : Fin m → Fin m → (Fin n → ℝ) → ℝ := fun i j x =>
              ((Φ.φ i j).toJordanDecomposition.posPart.rnDeriv τ x).toReal
                - ((Φ.φ i j).toJordanDecomposition.negPart.rnDeriv τ x).toReal with hH
            have hint : ∀ i j (u : (Fin n → ℝ) → ℝ), Integrable u (Φ.φ i j).totalVariation →
                Integrable (fun x => H i j x * u x) τ ∧ sIntegral (Φ.φ i j) u = ∫ x, H i j x * u x ∂τ := by
              intro i j u hu
              rw [SignedMeasure.totalVariation, integrable_add_measure] at hu
              have h1 := (integrable_toReal_rnDeriv_mul_iff (hpac i j)).2 hu.1
              have h2 := (integrable_toReal_rnDeriv_mul_iff (hnac i j)).2 hu.2
              refine ⟨by simp only [hH, sub_mul]; exact h1.sub h2, ?_⟩
              simp only [hH, sub_mul]
              rw [integral_sub h1 h2, integral_toReal_rnDeriv_mul (hpac i j),
                integral_toReal_rnDeriv_mul (hnac i j)]
              rfl
            have hHint : ∀ i j, Integrable (H i j) τ := fun i j => by
              simpa using (hint i j (fun _ => 1) (integrable_const _)).1
            have hset : ∀ i j (A : Set (Fin n → ℝ)), MeasurableSet A → Φ.φ i j A = ∫ x in A, H i j x ∂τ := by
              intro i j A hA
              have e : Φ.φ i j A = (Φ.φ i j).toJordanDecomposition.posPart.real A
                  - (Φ.φ i j).toJordanDecomposition.negPart.real A := by
                conv_lhs => rw [← (Φ.φ i j).toSignedMeasure_toJordanDecomposition]
                simp [JordanDecomposition.toSignedMeasure,
                  Measure.toSignedMeasure_apply_measurable hA]
              have h1 : Integrable (fun x => ((Φ.φ i j).toJordanDecomposition.posPart.rnDeriv τ x).toReal) τ :=
                by simpa using (integrable_toReal_rnDeriv_mul_iff (hpac i j) (f := fun _ => (1:ℝ))).2
                    (integrable_const _)
              have h2 : Integrable (fun x => ((Φ.φ i j).toJordanDecomposition.negPart.rnDeriv τ x).toReal) τ :=
                by simpa using (integrable_toReal_rnDeriv_mul_iff (hnac i j) (f := fun _ => (1:ℝ))).2
                    (integrable_const _)
              rw [e, hH, integral_sub h1.integrableOn h2.integrableOn, Measure.setIntegral_toReal_rnDeriv (hpac i j),
                Measure.setIntegral_toReal_rnDeriv (hnac i j)]
            have hq : ∀ v : Fin m → ℚ, ∀ᵐ x ∂τ, 0 ≤ ∑ i, ∑ j, (v i : ℝ) * H i j x * v j := by
              intro v
              have hI : ∀ i ∈ Finset.univ, Integrable (fun x => ∑ j, (v i : ℝ) * H i j x * v j) τ :=
                fun i _ => integrable_finsetSum _ fun j _ => ((hHint i j).const_mul _).mul_const _
              apply ae_nonneg_of_forall_setIntegral_nonneg (integrable_finsetSum _ hI)
              intro A hA _
              rw [integral_finsetSum _ fun i hi => (hI i hi).integrableOn]
              simp_rw [integral_finsetSum _ fun j _ => (((hHint _ j).const_mul _).mul_const _).integrableOn,
                integral_mul_const, integral_const_mul, ← hset _ _ A hA]
              have := (Φ.psd A hA).dotProduct_mulVec_nonneg (fun i => (v i : ℝ))
              simp only [dotProduct, mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum] at this
              refine this.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
            have hz : ∀ i j, ∀ᵐ x ∂τ, x ∉ Xset G → H i j x = 0 := by
              intro i j
              have h0 := ae_eq_zero_restrict_of_forall_setIntegral_eq_zero_real (μ := τ)
                (f := (Xset G)ᶜ.indicator (H i j)) (fun s _ _ => ((hHint i j).indicator hX.compl).integrableOn)
                (fun s hs _ => by
                  rw [integral_indicator hX.compl, Measure.restrict_restrict hX.compl, ← hset _ _ _ (hX.compl.inter hs)]
                  exact Φ.supp i j _ (hX.compl.inter hs) Set.inter_subset_left) MeasurableSet.univ
                (measure_ne_top _ _)
              rw [Measure.restrict_univ] at h0
              filter_upwards [h0] with x hx hxX
              simpa [Set.indicator_of_mem (show x ∈ (Xset G)ᶜ from hxX)] using hx
            have hall : ∀ᵐ x ∂τ, 0 ≤ ∑ i, ∑ j, H i j x * g i j x := by
              have h1 := ae_all_iff.2 hq
              have h2 : ∀ᵐ x ∂τ, ∀ i j, x ∉ Xset G → H i j x = 0 :=
                ae_all_iff.2 fun i => ae_all_iff.2 fun j => hz i j
              filter_upwards [h1, h2] with x hx1 hx2
              by_cases hxX : x ∈ Xset G
              · have hHp : (Matrix.of fun i j => H i j x).PosSemidef := by
                  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
                  · ext i j
                    simp only [conjTranspose_apply, star_trivial, Matrix.of_apply, hH, Φ.symm i j]
                  · intro v
                    refine DenseRange.induction_on (DenseRange.piMap fun _ => Rat.denseRange_cast) v
                      (p := fun v : Fin m → ℝ => 0 ≤ star v ⬝ᵥ (Matrix.of fun i j => H i j x) *ᵥ v) ?_ ?_
                    · exact isClosed_le continuous_const (by
                        simp only [dotProduct, mulVec, star_trivial]; fun_prop)
                    · intro w
                      have := hx1 w
                      simp only [dotProduct, mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum]
                      refine this.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                        simp only [Pi.map_apply]; ring)
                have hS := ((hgm x hxX).hadamard hHp).dotProduct_mulVec_nonneg (fun _ => 1)
                simp only [dotProduct, mulVec, star_trivial, hadamard_apply, Matrix.of_apply, mul_one,
                  one_mul] at hS
                refine hS.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
              · simp [hx2 _ _ hxX]
            have hsum : ∑ i, ∑ j, sIntegral (Φ.φ i j) (g i j) = ∫ x, ∑ i, ∑ j, H i j x * g i j x ∂τ := by
              rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j _ (hgi i j)).1]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [integral_finsetSum _ fun j _ => (hint i j _ (hgi i j)).1]
              exact Finset.sum_congr rfl fun j _ => (hint i j _ (hgi i j)).2
            rw [hsum]
            exact integral_nonneg_of_ae hall
            )
          let L : Fin m → Fin m → MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ := fun i j =>
            { toFun := fun p => sIntegral (Φ.φ i j) (fun x => eval x p)
              map_add' := by
                intro p p'
                have hp := Φ.integrable i j p
                have hp' := Φ.integrable i j p'
                rw [MeasureTheory.SignedMeasure.totalVariation, MeasureTheory.integrable_add_measure] at hp hp'
                simp only [sIntegral, map_add]
                rw [MeasureTheory.integral_add hp.1 hp'.1, MeasureTheory.integral_add hp.2 hp'.2]
                ring
              map_smul' := by
                intro c p
                simp only [sIntegral, smul_eval, RingHom.id_apply, smul_eq_mul,
                  MeasureTheory.integral_const_mul]
                ring }
          have hLapp : ∀ i j p, L i j p = sIntegral (Φ.φ i j) (fun x => eval x p) := fun _ _ _ => rfl
          set Q : Fin m → Fin m → MvPolynomial (Fin n) ℝ := fun i j =>
            ∑ β ∈ suppMat (Py P), C (eval ystar (monomial β (1 : ℝ))) * Pbeta P β i j with hQdef
          have hQ : ∀ i j x, eval x (Q i j) = eval (Sum.elim ystar x) (P i j) := by
            intro i j x
            rw [hPev]; simp [hQdef, map_sum]
          have hpoly : ∀ i j (p : MvPolynomial (Fin n) ℝ) (S : Finset (Fin n →₀ ℕ)), p.support ⊆ S →
              L i j p = ∑ α ∈ S, coeff α p * L i j (monomial α 1) := by
            intro i j p S hS
            conv_lhs => rw [p.as_sum, Finset.sum_subset hS (fun α _ hα => by
              rw [MvPolynomial.notMem_support_iff] at hα; simp [hα])]
            rw [map_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [show monomial α (coeff α p) = coeff α p • monomial α (1 : ℝ) by
              rw [smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
          have hexp : eval ystar (rieszP Φ.moments P) = ∑ i, ∑ j, L j i (Q i j) := by
            have e1 : ∀ i j, L j i (Q i j) = ∑ β ∈ suppMat (Py P), eval ystar (monomial β (1 : ℝ)) *
                ∑ α ∈ suppMat (Pbeta P β), coeff α (Pbeta P β i j) * L j i (monomial α 1) := by
              intro i j
              simp only [hQdef, map_sum]
              refine Finset.sum_congr rfl fun β _ => ?_
              have hsub : (Pbeta P β i j).support ⊆ suppMat (Pbeta P β) := fun α hα => by
                unfold suppMat
                exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hα⟩
              rw [← smul_eq_C_mul, map_smul, smul_eq_mul, hpoly j i _ _ hsub]
            simp only [e1]
            conv_rhs => enter [2, i]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            simp only [rieszP, map_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [show monomial β (riesz Φ.moments (Pbeta P β))
                = riesz Φ.moments (Pbeta P β) • monomial β (1 : ℝ) by
              rw [smul_monomial, smul_eq_mul, mul_one], smul_eval]
            simp only [riesz, Matrix.trace, Matrix.diag, Matrix.mul_apply, coeffMat, Matrix.map_apply,
              PSDMatMeasure.moments, Matrix.of_apply, ← hLapp, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => by ring
          rw [hexp, Finset.sum_comm]
          refine hW (fun a b x => eval x (Q b a)) ?_ ?_
          · intro x hx
            have := hyF.2 x hx
            convert this using 1
            ext a b
            simp [hQ, evalP, hP.apply]
          · intro a b; exact Φ.integrable a b _
        simp only [map_sub, eval_C] at h0
        linarith
      -- strong (Lagrangian) duality under Slater (Assumption 3)
      have hD : (fstar f θ P G : EReal) ≤ ftilde f θ P G := by
        have F1 : ∀ {ι : Type} [Fintype ι] (K : Set (ι → ℝ)), IsCompact K →
            IsCompact (convexHull ℝ K) := by
          intro ι _ K hK
          rcases K.eq_empty_or_nonempty with hE | ⟨k0, hk0⟩
          · simp [hE]
          set d := Fintype.card ι
          have hEq : convexHull ℝ K = (fun p : (Fin (d+1) → ℝ) × (Fin (d+1) → ι → ℝ) =>
              ∑ i, p.1 i • p.2 i) '' (stdSimplex ℝ (Fin (d+1)) ×ˢ Set.pi Set.univ (fun _ => K)) := by
            apply Set.Subset.antisymm
            · intro x hx
              obtain ⟨ι', _, z, w, hzK, hz, hw0, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
              have hcard : Fintype.card ι' ≤ Fintype.card (Fin (d+1)) := by
                have h1 := hz.card_le_finrank_succ
                have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ d := by
                  have := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
                  simpa [d] using this
                simp only [Fintype.card_fin]; omega
              obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
              refine ⟨(Function.extend e w 0, Function.extend e z (fun _ => k0)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
              · intro j
                by_cases hj : ∃ i, e i = j
                · obtain ⟨i, rfl⟩ := hj
                  dsimp only; rw [e.injective.extend_apply]; exact (hw0 i).le
                · dsimp only; rw [Function.extend_apply' _ _ _ hj]; simp
              · dsimp only
                have hs : ∀ (g : Fin (d+1) → ℝ), (∀ j, j ∉ Finset.univ.map e → g j = 0) →
                    ∑ j, g j = ∑ i, g (e i) := by
                  intro g hg
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
                    (fun j _ hj => hg j hj), Finset.sum_map]
                rw [hs]
                · simp only [e.injective.extend_apply]; exact hw1
                · intro j hj
                  have : ¬ ∃ i, e i = j := by
                    rintro ⟨i, rfl⟩; exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i))
                  rw [Function.extend_apply' _ _ _ this]; simp
              · intro j _
                by_cases hj : ∃ i, e i = j
                · obtain ⟨i, rfl⟩ := hj
                  simp only
                  rw [e.injective.extend_apply]; exact hzK ⟨i, rfl⟩
                · simp only
                  rw [Function.extend_apply' _ _ _ hj]; exact hk0
              · simp only
                rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
                · simp only [e.injective.extend_apply]; exact hx
                · intro j _ hj
                  have : ¬ ∃ i, e i = j := by
                    rintro ⟨i, rfl⟩; exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i))
                  rw [Function.extend_apply' _ _ _ this]; simp
            · rintro x ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
              exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw0 i) hw1
                (fun i _ => subset_convexHull ℝ K (hz i (Set.mem_univ _)))
          rw [hEq]
          refine ((isCompact_stdSimplex ℝ (Fin (d+1))).prod (isCompact_univ_pi fun _ => hK)).image ?_
          fun_prop
        have F2 : ∀ {ι : Type} [Fintype ι] (K : Set (ι → ℝ)), IsCompact K → IsCompact (convexHull ℝ K) →
            ∀ (ub : ι → ℝ), (∀ k ∈ K, 0 < k ⬝ᵥ ub) → ∀ (c : ι → ℝ),
            (∀ z : ι → ℝ, (∀ k ∈ K, 0 ≤ k ⬝ᵥ z) → 0 ≤ c ⬝ᵥ z) →
            ∃ (N : ℕ) (a : Fin N → ℝ) (kk : Fin N → ι → ℝ), (∀ i, 0 ≤ a i) ∧ (∀ i, kk i ∈ K) ∧
              c = ∑ i, a i • kk i := by
          intro ι _ K hK hKc ub hpos c hc
          classical
          rcases K.eq_empty_or_nonempty with hKe | ⟨k0, hk0⟩
          · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
            have h := hc (-c) (by simp [hKe])
            have h2 : ∑ i, c i * c i ≤ 0 := by
              have : c ⬝ᵥ -c = -(∑ i, c i * c i) := by simp [dotProduct]
              linarith
            have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (c i))).1
              (le_antisymm h2 (Finset.sum_nonneg fun i _ => mul_self_nonneg (c i)))
            simp only [Finset.univ_eq_empty, Finset.sum_empty]
            funext i
            simpa using h3 i (Finset.mem_univ i)
          set Cone : Set (ι → ℝ) := {x | ∃ l : ℝ, 0 ≤ l ∧ ∃ c' ∈ convexHull ℝ K, x = l • c'} with hCone
          have hconv : Convex ℝ Cone := by
            rintro x ⟨l1, hl1, c1, hc1, rfl⟩ y ⟨l2, hl2, c2, hc2, rfl⟩ a b ha hb hab
            by_cases hL : a * l1 + b * l2 = 0
            · have h1 : a * l1 = 0 := by nlinarith [mul_nonneg ha hl1, mul_nonneg hb hl2]
              have h2 : b * l2 = 0 := by nlinarith [mul_nonneg ha hl1, mul_nonneg hb hl2]
              refine ⟨0, le_rfl, c1, hc1, ?_⟩
              rw [smul_smul, smul_smul, h1, h2]; simp
            · have hLp : 0 < a * l1 + b * l2 :=
                lt_of_le_of_ne (add_nonneg (mul_nonneg ha hl1) (mul_nonneg hb hl2)) (Ne.symm hL)
              refine ⟨a * l1 + b * l2, hLp.le, (a * l1 / (a*l1+b*l2)) • c1 + (b * l2 / (a*l1+b*l2)) • c2,
                convex_convexHull ℝ K hc1 hc2 (div_nonneg (mul_nonneg ha hl1) hLp.le)
                  (div_nonneg (mul_nonneg hb hl2) hLp.le) (by rw [← add_div, div_self hL]), ?_⟩
              rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
              congr 2 <;> field_simp
          have hcont : Continuous fun k : ι → ℝ => k ⬝ᵥ ub := by
            show Continuous fun k : ι → ℝ => ∑ i, k i * ub i
            exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
          obtain ⟨kmin, hkmin, hmin⟩ := hK.exists_isMinOn ⟨k0, hk0⟩ hcont.continuousOn
          set δ := kmin ⬝ᵥ ub with hδdef
          have hδ : 0 < δ := hpos kmin hkmin
          have hhull : ∀ x ∈ convexHull ℝ K, δ ≤ x ⬝ᵥ ub := by
            have : convexHull ℝ K ⊆ {x | δ ≤ x ⬝ᵥ ub} := by
              refine convexHull_min (fun k hk => (isMinOn_iff.1 hmin) k hk) ?_
              intro x hx y hy a b ha hb hab
              simp only [Set.mem_setOf_eq, add_dotProduct, smul_dotProduct, smul_eq_mul] at hx hy ⊢
              nlinarith
            exact fun x hx => this hx
          have hclosed : IsClosed Cone := by
            rw [← closure_subset_iff_isClosed]
            intro x hx
            set M := x ⬝ᵥ ub + 1 with hM
            have hU : IsOpen {y : ι → ℝ | y ⬝ᵥ ub < M} := isOpen_lt hcont continuous_const
            have hxU : x ∈ {y : ι → ℝ | y ⬝ᵥ ub < M} := by simp [hM]
            have hD : IsCompact ((fun p : ℝ × (ι → ℝ) => p.1 • p.2) ''
                (Set.Icc 0 (M/δ) ×ˢ convexHull ℝ K)) :=
              (isCompact_Icc.prod hKc).image continuous_smul
            have hsub : {y : ι → ℝ | y ⬝ᵥ ub < M} ∩ Cone ⊆ (fun p : ℝ × (ι → ℝ) => p.1 • p.2) ''
                (Set.Icc 0 (M/δ) ×ˢ convexHull ℝ K) := by
              rintro y ⟨hyM, l, hl, c', hc', rfl⟩
              refine ⟨(l, c'), ⟨⟨hl, ?_⟩, hc'⟩, rfl⟩
              have := hhull c' hc'
              simp only [Set.mem_setOf_eq, smul_dotProduct, smul_eq_mul] at hyM
              rw [le_div_iff₀ hδ]; nlinarith
            have h1 := hU.inter_closure ⟨hxU, hx⟩
            have h2 := closure_mono hsub h1
            rw [hD.isClosed.closure_eq] at h2
            obtain ⟨⟨l, c'⟩, ⟨⟨hl, _⟩, hc'⟩, rfl⟩ := h2
            exact ⟨l, hl, c', hc', rfl⟩
          have hcmem : c ∈ Cone := by
            by_contra hnot
            obtain ⟨g, u, hgc, hgu⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
            have h0 : (0 : ι → ℝ) ∈ Cone := ⟨0, le_rfl, k0, subset_convexHull ℝ K hk0, by simp⟩
            have hu0 : u < 0 := by simpa using hgu 0 h0
            have hgk : ∀ k ∈ K, 0 ≤ g k := by
              intro k hk
              by_contra hneg; push Not at hneg
              have := hgu ((u / g k) • k) ⟨u / g k, div_nonneg_of_nonpos hu0.le hneg.le, k,
                subset_convexHull ℝ K hk, rfl⟩
              rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
              exact lt_irrefl _ this
            set z : ι → ℝ := fun β => g (fun j => if β = j then 1 else 0) with hz
            have hg : ∀ x : ι → ℝ, g x = x ⬝ᵥ z := by
              intro x
              have := LinearMap.pi_apply_eq_sum_univ (g : (ι → ℝ) →ₗ[ℝ] ℝ) x
              simpa [dotProduct, hz] using this
            have := hc z (fun k hk => (hg k) ▸ hgk k hk)
            rw [← hg] at this
            linarith
          obtain ⟨l, hl, c', hc', rfl⟩ := hcmem
          obtain ⟨κ, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hc'
          let e := Fintype.equivFin κ
          refine ⟨Fintype.card κ, fun i => l * w (e.symm i), fun i => z (e.symm i),
            fun i => mul_nonneg hl (hw0 _), fun i => hz _, ?_⟩
          rw [e.symm.sum_comp (fun k => (l * w k) • z k), Finset.smul_sum]
          simp [smul_smul]
        have F3 : ∀ {ι : Type} [Fintype ι] (Y : Set (Fin ℓ → ℝ)) (F : (Fin ℓ → ℝ) → ℝ),
            ConvexOn ℝ Y F → ∀ (K : Set (ι → ℝ)), IsCompact K → ∀ (u : (Fin ℓ → ℝ) → ι → ℝ),
            (∀ k ∈ K, ConcaveOn ℝ Y (fun y => k ⬝ᵥ u y)) → ∀ ybar ∈ Y, (∀ k ∈ K, 0 < k ⬝ᵥ u ybar) →
            ∀ ystar ∈ Y, (∀ y ∈ Y, (∀ k ∈ K, 0 ≤ k ⬝ᵥ u y) → F ystar ≤ F y) →
            ∃ c : ι → ℝ, (∀ z : ι → ℝ, (∀ k ∈ K, 0 ≤ k ⬝ᵥ z) → 0 ≤ c ⬝ᵥ z) ∧
              ∀ y ∈ Y, F ystar + c ⬝ᵥ u y ≤ F y := by
          intro ι _ Y F hF K hK u hu ybar hybar hsl ystar hys hopt
          classical
          obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ k ∈ K, δ ≤ k ⬝ᵥ u ybar := by
            rcases K.eq_empty_or_nonempty with h | h
            · exact ⟨1, one_pos, by simp [h]⟩
            · have hc : Continuous fun k : ι → ℝ => k ⬝ᵥ u ybar := by
                simp only [dotProduct]; fun_prop
              obtain ⟨k0, hk0, hmin⟩ := hK.exists_isMinOn h hc.continuousOn
              exact ⟨_, hsl k0 hk0, fun k hk => hmin hk⟩
          obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
          set R : ℝ := max R0 0 with hRdef
          have hR : ∀ k ∈ K, ‖k‖ ≤ R := fun k hk => (hR0 k hk).trans (le_max_left _ _)
          have hRnn : 0 ≤ R := le_max_right _ _
          have hbound : ∀ k ∈ K, ∀ w : ι → ℝ, |k ⬝ᵥ w| ≤ Fintype.card ι * (R * ‖w‖) := by
            intro k hk w
            calc |k ⬝ᵥ w| = |∑ i, k i * w i| := rfl
              _ ≤ ∑ i, |k i * w i| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i : ι, R * ‖w‖ := by
                  apply Finset.sum_le_sum
                  intro i _
                  rw [abs_mul]
                  have h1 : |k i| ≤ R := by
                    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm k i).trans (hR k hk)
                  have h2 : |w i| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i
                  exact mul_le_mul h1 h2 (abs_nonneg _) hRnn
              _ = Fintype.card ι * (R * ‖w‖) := by simp
          set A : Set (ℝ × (ι → ℝ)) := {p | ∃ y ∈ Y, ∃ ε > 0, F y < p.1 ∧ ∀ k ∈ K, ε ≤ k ⬝ᵥ (u y - p.2)}
            with hAdef
          have hconv : Convex ℝ A := by
            rintro p1 ⟨y1, hy1, ε1, hε1, hF1, hk1⟩ p2 ⟨y2, hy2, ε2, hε2, hF2, hk2⟩ a b ha hb hab
            refine ⟨a • y1 + b • y2, hF.1 hy1 hy2 ha hb hab, min ε1 ε2, lt_min hε1 hε2, ?_, ?_⟩
            · have h1 := hF.2 hy1 hy2 ha hb hab
              simp only [smul_eq_mul] at h1
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              have : 0 < a * (p1.1 - F y1) + b * (p2.1 - F y2) := by
                rcases ha.lt_or_eq with ha' | ha'
                · nlinarith [mul_pos ha' (sub_pos.2 hF1), mul_nonneg hb (sub_pos.2 hF2).le]
                · subst ha'; simp at hab; subst hab; simp; linarith
              nlinarith
            · intro k hk
              have h1 := (hu k hk).2 hy1 hy2 ha hb hab
              simp only [smul_eq_mul] at h1
              have e1 := hk1 k hk
              have e2 := hk2 k hk
              simp only [Prod.snd_add, Prod.smul_snd, dotProduct_sub, dotProduct_add,
                dotProduct_smul, smul_eq_mul] at e1 e2 ⊢
              have m1 := min_le_left ε1 ε2
              have m2 := min_le_right ε1 ε2
              nlinarith [mul_le_mul_of_nonneg_left m1 ha, mul_le_mul_of_nonneg_left m2 hb,
                mul_le_mul_of_nonneg_left e1 ha, mul_le_mul_of_nonneg_left e2 hb]
          have hopen : IsOpen A := by
            rw [Metric.isOpen_iff]
            rintro p ⟨y, hy, ε, hε, hFy, hkA⟩
            set D : ℝ := Fintype.card ι * R + 1 with hD
            have hDpos : 0 < D := by positivity
            refine ⟨min (p.1 - F y) (ε / (2 * D)), lt_min (by linarith) (by positivity), ?_⟩
            intro q hq
            rw [Metric.mem_ball, Prod.dist_eq] at hq
            have hq1 : dist q.1 p.1 < p.1 - F y := (le_max_left _ _).trans_lt (hq.trans_le (min_le_left _ _))
            have hq2 : dist q.2 p.2 < ε / (2 * D) :=
              (le_max_right _ _).trans_lt (hq.trans_le (min_le_right _ _))
            rw [Real.dist_eq] at hq1
            rw [dist_eq_norm] at hq2
            refine ⟨y, hy, ε / 2, by positivity, ?_, ?_⟩
            · have := neg_abs_le (q.1 - p.1); linarith
            · intro k hk
              have hb := hbound k hk (p.2 - q.2)
              have e : k ⬝ᵥ (u y - q.2) = k ⬝ᵥ (u y - p.2) + k ⬝ᵥ (p.2 - q.2) := by
                rw [← dotProduct_add]; congr 1; abel
              have hn : ‖p.2 - q.2‖ = ‖q.2 - p.2‖ := norm_sub_rev _ _
              have h3 : (Fintype.card ι : ℝ) * (R * ‖p.2 - q.2‖) ≤ D * ‖p.2 - q.2‖ := by
                rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); linarith
              have h4 : D * ‖p.2 - q.2‖ ≤ D * (ε / (2 * D)) := by
                apply mul_le_mul_of_nonneg_left _ hDpos.le; rw [hn]; exact hq2.le
              have h5 : D * (ε / (2 * D)) = ε / 2 := by field_simp
              have h6 := neg_abs_le (k ⬝ᵥ (p.2 - q.2))
              have := hkA k hk
              linarith
          have hnot : ((F ystar, (0 : ι → ℝ)) : ℝ × (ι → ℝ)) ∉ A := by
            rintro ⟨y, hy, ε, hε, hFy, hk⟩
            have := hopt y hy (fun k hk' => by have := hk k hk'; simp at this; linarith)
            simp at hFy; linarith
          obtain ⟨φ, hφ⟩ := _root_.geometric_hahn_banach_open_point hconv hopen hnot
          set ψ : (ι → ℝ) →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) with hψdef
          set α : ℝ := φ ((1 : ℝ), (0 : ι → ℝ)) with hαdef
          have hdec : ∀ (t : ℝ) (w : ι → ℝ), φ (t, w) = t * α + ψ w := by
            intro t w
            rw [show ((t, w) : ℝ × (ι → ℝ)) = t • ((1 : ℝ), (0 : ι → ℝ)) + ((0 : ℝ), w) by ext <;> simp,
              map_add, map_smul, smul_eq_mul]
            rfl
          have hsy : F ystar ≤ F ybar := hopt ybar hybar (fun k hk => (hsl k hk).le)
          have hα : α < 0 := by
            have hm : ((F ybar + 1, (0 : ι → ℝ)) : ℝ × (ι → ℝ)) ∈ A :=
              ⟨ybar, hybar, δ, hδ, by simp, fun k hk => by simpa using hδK k hk⟩
            have := hφ _ hm
            rw [hdec, hdec, map_zero] at this
            by_contra h; push Not at h
            nlinarith
          have hψnn : ∀ z : ι → ℝ, (∀ k ∈ K, 0 ≤ k ⬝ᵥ z) → 0 ≤ ψ z := by
            intro z hz
            by_contra hneg; push Not at hneg
            set C : ℝ := F ystar * α - (F ybar + 1) * α with hC
            have hCpos : 0 < C := by rw [hC]; nlinarith
            set lam : ℝ := C / (-ψ z) with hlam
            have hlam0 : 0 ≤ lam := div_nonneg hCpos.le (by linarith)
            have hm : ((F ybar + 1, -(lam • z)) : ℝ × (ι → ℝ)) ∈ A := by
              refine ⟨ybar, hybar, δ, hδ, by simp, fun k hk => ?_⟩
              simp only [sub_neg_eq_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
              have := hδK k hk
              have := mul_nonneg hlam0 (hz k hk)
              linarith
            have := hφ _ hm
            rw [hdec, hdec, map_neg, map_smul, smul_eq_mul, map_zero] at this
            have e : lam * ψ z = -C := by
              have hz0 : ψ z ≠ 0 := hneg.ne
              rw [hlam, div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hz0]; ring
            linarith
          have hmain : ∀ y ∈ Y, F y * α + ψ (u y) ≤ F ystar * α := by
            intro y hy
            have hin : ∀ e > 0, F y * α + ψ (u y) + e * (α - ψ (u ybar)) < F ystar * α := by
              intro e he
              have hm : ((F y + e, u y - e • u ybar) : ℝ × (ι → ℝ)) ∈ A := by
                refine ⟨y, hy, e * δ, by positivity, by simp; linarith, fun k hk => ?_⟩
                simp only [sub_sub_cancel, dotProduct_smul, smul_eq_mul]
                exact mul_le_mul_of_nonneg_left (hδK k hk) he.le
              have := hφ _ hm
              rw [hdec, hdec, map_sub, map_smul, smul_eq_mul, map_zero] at this
              linarith
            by_contra h; push Not at h
            set d : ℝ := F y * α + ψ (u y) - F ystar * α with hd
            have hdpos : 0 < d := by linarith
            set M : ℝ := |α - ψ (u ybar)| + 1 with hM
            have hMpos : 0 < M := by positivity
            have := hin (d / M) (div_pos hdpos hMpos)
            have h1 : -(d / M) * |α - ψ (u ybar)| ≤ d / M * (α - ψ (u ybar)) := by
              have := neg_abs_le (α - ψ (u ybar))
              nlinarith [div_pos hdpos hMpos]
            have h2 : d / M * |α - ψ (u ybar)| < d := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ hMpos]; rw [hM]; nlinarith
            linarith
          have hψsum : ∀ w : ι → ℝ, ψ w = ∑ β, w β * ψ (Pi.single β 1) := by
            intro w
            conv_lhs => rw [pi_eq_sum_univ w]
            rw [map_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [map_smul, smul_eq_mul]
            congr 2
            ext j
            by_cases h : β = j
            · subst h; simp
            · simp [h, Pi.single_apply, Ne.symm h]
          set c : ι → ℝ := fun β => ψ (Pi.single β 1) / (-α) with hc
          have hcdot : ∀ w, c ⬝ᵥ w = ψ w / (-α) := by
            intro w
            rw [hψsum, Finset.sum_div]
            simp only [dotProduct, hc]
            refine Finset.sum_congr rfl fun β _ => by ring
          refine ⟨c, fun z hz => ?_, fun y hy => ?_⟩
          · rw [hcdot]; exact div_nonneg (hψnn z hz) (by linarith)
          · rw [hcdot]
            have := hmain y hy
            have hna : 0 < -α := by linarith
            have : ψ (u y) / (-α) ≤ F y - F ystar := by
              rw [div_le_iff₀ hna]; nlinarith
            linarith
        have F4 : ∀ (N : ℕ) (pts : Fin N → Fin n → ℝ), (∀ k, pts k ∈ Xset G) →
            ∀ (W : Fin N → Matrix (Fin m) (Fin m) ℝ), (∀ k, (W k).PosSemidef) →
            ∃ Φ : PSDMatMeasure m G, ∀ (i j : Fin m) (p : MvPolynomial (Fin n) ℝ),
              sIntegral (Φ.φ i j) (fun x => eval x p) = ∑ k, W k i j * eval (pts k) p := by
          intro N pts hpts W hW
          have hsub : ∀ (μ ν : MeasureTheory.Measure (Fin n → ℝ)) [MeasureTheory.IsFiniteMeasure μ]
              [MeasureTheory.IsFiniteMeasure ν] (g : (Fin n → ℝ) → ℝ),
              MeasureTheory.Integrable g μ → MeasureTheory.Integrable g ν →
              MeasureTheory.Integrable g (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation ∧
              sIntegral (μ.toSignedMeasure - ν.toSignedMeasure) g = (∫ x, g x ∂μ) - ∫ x, g x ∂ν := by
            open MeasureTheory in
            intro μ ν _ _ g hμ hν
            have hj := Measure.toJordanDecomposition_toSignedMeasure_sub (μ := μ) (ν := ν)
            have hp : (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart = μ - ν := by
              rw [hj]; rfl
            have hn : (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart = ν - μ := by
              rw [hj]; rfl
            have hpi : Integrable g (μ - ν) := hμ.mono_measure Measure.sub_le
            have hni : Integrable g (ν - μ) := hν.mono_measure Measure.sub_le
            refine ⟨?_, ?_⟩
            · rw [SignedMeasure.totalVariation, hp, hn]
              exact hpi.add_measure hni
            · have heq : (μ - ν) + ν = (ν - μ) + μ := by
                rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
                  Measure.toSignedMeasure_add]
                have h1 := (μ.toSignedMeasure - ν.toSignedMeasure).toSignedMeasure_toJordanDecomposition
                rw [hj] at h1
                have h2 : (Measure.jordanDecompositionOfToSignedMeasureSub μ ν).toSignedMeasure
                    = (μ - ν).toSignedMeasure - (ν - μ).toSignedMeasure := rfl
                rw [h2] at h1
                have h3 := congrArg (· + ν.toSignedMeasure + (ν - μ).toSignedMeasure) h1
                rw [show (μ - ν).toSignedMeasure + ν.toSignedMeasure
                    = (μ - ν).toSignedMeasure - (ν - μ).toSignedMeasure + ν.toSignedMeasure
                      + (ν - μ).toSignedMeasure by abel, h3]
                abel
              have e := congrArg (fun ρ => ∫ x, g x ∂ρ) heq
              rw [integral_add_measure hpi hν, integral_add_measure hni hμ] at e
              simp only [sIntegral, hp, hn]
              linarith

          open MeasureTheory in (
          let μ : Fin m → Fin m → Measure (Fin n → ℝ) := fun i j =>
            ∑ k, ENNReal.ofReal (W k i j) • Measure.dirac (pts k)
          let ν : Fin m → Fin m → Measure (Fin n → ℝ) := fun i j =>
            ∑ k, ENNReal.ofReal (-W k i j) • Measure.dirac (pts k)
          have hfin : ∀ (c : Fin N → ℝ), IsFiniteMeasure (∑ k, ENNReal.ofReal (c k) • Measure.dirac (pts k)) := by
            intro c
            constructor
            simp [Measure.coe_finsetSum, Finset.sum_apply]
          have hint : ∀ (c : Fin N → ℝ) (g : (Fin n → ℝ) → ℝ),
              Integrable g (∑ k, ENNReal.ofReal (c k) • Measure.dirac (pts k)) ∧
              ∫ x, g x ∂(∑ k, ENNReal.ofReal (c k) • Measure.dirac (pts k))
                = ∑ k, max (c k) 0 * g (pts k) := by
            intro c g
            have hi : ∀ k ∈ Finset.univ, Integrable g (ENNReal.ofReal (c k) • Measure.dirac (pts k)) :=
              fun k _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
            refine ⟨integrable_finsetSum_measure.2 hi, ?_⟩
            rw [integral_finsetSum_measure hi]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal', smul_eq_mul]
          have hreal : ∀ (c : Fin N → ℝ) (A : Set (Fin n → ℝ)), MeasurableSet A →
              (∑ k, ENNReal.ofReal (c k) • Measure.dirac (pts k)).real A
                = ∑ k, max (c k) 0 * A.indicator 1 (pts k) := by
            intro c A hA
            have := (hint c (A.indicator 1)).2
            rw [integral_indicator_one hA] at this
            exact this
          have hφA : ∀ i j (A : Set (Fin n → ℝ)), MeasurableSet A →
              ((μ i j).toSignedMeasure - (ν i j).toSignedMeasure) A
                = ∑ k, W k i j * A.indicator 1 (pts k) := by
            intro i j A hA
            have := hfin (fun k => W k i j); have := hfin (fun k => -W k i j)
            rw [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hA,
              Measure.toSignedMeasure_apply_measurable hA, hreal _ A hA, hreal _ A hA,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rcases le_total 0 (W k i j) with h | h
            · rw [max_eq_left h, max_eq_right (by linarith)]; ring
            · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          have hsym : ∀ k i j, W k i j = W k j i := by
            intro k i j
            have := congrFun (congrFun (hW k).1 j) i
            simpa using this
          let φ : Fin m → Fin m → SignedMeasure (Fin n → ℝ) := fun i j =>
            @Measure.toSignedMeasure _ _ (μ i j) (hfin (fun k => W k i j))
              - @Measure.toSignedMeasure _ _ (ν i j) (hfin (fun k => -W k i j))
          refine ⟨{ φ := φ, symm := ?_, supp := ?_, psd := ?_, integrable := ?_ }, ?_⟩
          · intro i j
            simp only [φ, μ, ν, hsym _ i j]
          · intro i j A hA hAX
            rw [hφA i j A hA]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [Set.indicator_of_notMem (fun h => hAX h (hpts k)), mul_zero]
          · intro A hA
            have e : (Matrix.of fun i j => φ i j A)
                = ∑ k, (A.indicator 1 (pts k) : ℝ) • W k := by
              ext i j
              rw [Matrix.of_apply, hφA i j A hA, Matrix.sum_apply]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [mul_comm]
            rw [e]
            refine posSemidef_sum _ fun k _ => (hW k).smul ?_
            by_cases h : pts k ∈ A <;> simp [h]
          · intro i j p
            have := hfin (fun k => W k i j); have := hfin (fun k => -W k i j)
            exact (hsub _ _ _ (hint _ _).1 (hint _ _).1).1
          · intro i j p
            have := hfin (fun k => W k i j); have := hfin (fun k => -W k i j)
            rw [(hsub _ _ _ (hint _ _).1 (hint _ _).1).2, (hint _ _).2, (hint _ _).2,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rcases le_total 0 (W k i j) with h | h
            · rw [max_eq_left h, max_eq_right (by linarith)]; ring
            · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          )
        -- convexity of SOS-convex polynomials
        have hconv : ∀ h : MvPolynomial (Fin ℓ) ℝ, IsSOSConvex h →
            ConvexOn ℝ Set.univ (fun y => eval y h) := by
          intro h hh
          refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
          set w : Fin ℓ → ℝ := a • y + b • z with hw
          have g1 := mul_le_mul_of_nonneg_left (hgrad h hh w y) ha
          have g2 := mul_le_mul_of_nonneg_left (hgrad h hh w z) hb
          have hsum : a * (∑ i, eval w (pderiv i h) * (y i - w i))
              + b * (∑ i, eval w (pderiv i h) * (z i - w i)) = 0 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun i _ => ?_
            have : w i = a * y i + b * z i := by simp [hw]
            rw [this]
            linear_combination (-(eval w (pderiv i h)) * (a * y i + b * z i)) * hab
          have hww : eval w h = a * eval w h + b * eval w h := by rw [← add_mul, hab, one_mul]
          simp only [smul_eq_mul]
          rw [mul_add] at g1 g2
          linarith
        have hYc : Convex ℝ (Yset θ) := by
          intro y hy z hz a b ha hb hab j
          have := (hconv _ (h1.2.1 j)).2 (Set.mem_univ y) (Set.mem_univ z) ha hb hab
          simp only [map_neg, smul_eq_mul] at this
          have h1' := hy j
          have h2' := hz j
          show 0 ≤ eval (a • y + b • z) (θ j)
          nlinarith [mul_nonneg ha h1', mul_nonneg hb h2']
        -- the finite-dimensional data
        let ι : Type := ↥(suppMat (Py P))
        let u : (Fin ℓ → ℝ) → ι → ℝ := fun y β => eval y (monomial β.1 (1 : ℝ))
        let kf : (Fin n → ℝ) → (Fin m → ℝ) → ι → ℝ := fun x v β =>
          ∑ i, ∑ j, v i * eval x (Pbeta P β.1 i j) * v j
        have hku : ∀ x v y, kf x v ⬝ᵥ u y = ∑ i, ∑ j, v i * eval (Sum.elim y x) (P i j) * v j := by
          intro x v y
          simp only [hPev, dotProduct, kf, u, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_coe_sort (suppMat (Py P))]
          exact Finset.sum_congr rfl fun β _ => by ring
        let K : Set (ι → ℝ) :=
          (fun p : (Fin n → ℝ) × (Fin m → ℝ) => kf p.1 p.2) '' (Xset G ×ˢ Metric.sphere 0 1)
        have hK : IsCompact K := by
          refine (h1.2.2.2.prod (isCompact_sphere 0 1)).image ?_
          refine continuous_pi fun β => ?_
          refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
          exact Continuous.mul (Continuous.mul (by fun_prop)
            ((MvPolynomial.continuous_eval _).comp continuous_fst)) (by fun_prop)
        have hquad : ∀ x y v, eval y (quadForm (-(Patx P x)) v)
            = -∑ i, ∑ j, v i * eval (Sum.elim y x) (P i j) * v j := by
          intro x y v
          simp [quadForm, Patx, hPatx, Finset.sum_neg_distrib]
        have hu : ∀ k ∈ K, ConcaveOn ℝ (Yset θ) (fun y => k ⬝ᵥ u y) := by
          rintro _ ⟨⟨x, v⟩, ⟨hx, _⟩, rfl⟩
          have e : (fun y => kf x v ⬝ᵥ u y) = fun y => -(eval y (quadForm (-(Patx P x)) v)) := by
            funext y; rw [hku, hquad, neg_neg]
          simp only
          rw [e]
          exact ((hconv _ (h1.2.2.1 x hx v)).subset (Set.subset_univ _) hYc).neg
        obtain ⟨ybar, hybY, -, hPD⟩ := h3
        have hdot : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ),
            star v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, v i * M i j * v j := by
          intro M v
          simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hslater : ∀ k ∈ K, 0 < k ⬝ᵥ u ybar := by
          rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
          have hv0 : v ≠ 0 := by
            intro h0; simp [h0] at hv
          have := (hPD x hx).dotProduct_mulVec_pos hv0
          rw [hdot] at this
          simp only [hku]
          simpa [evalP] using this
        have hopt : ∀ y ∈ Yset θ, (∀ k ∈ K, 0 ≤ k ⬝ᵥ u y) →
            (fun y => eval y f) ystar ≤ (fun y => eval y f) y := by
          intro y hy hk
          refine hymin y ⟨hy, fun x hx => ?_⟩
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
          · ext i j
            simp [evalP, hP.apply i j]
          · intro v
            rw [hdot]
            by_cases hv : v = 0
            · simp [hv]
            have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
            have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
              simp [norm_smul, hn.ne']
            have := hk _ ⟨⟨x, _⟩, ⟨hx, hw⟩, rfl⟩
            simp only [hku] at this
            have e : ∑ i, ∑ j, (‖v‖⁻¹ • v) i * eval (Sum.elim y x) (P i j) * (‖v‖⁻¹ • v) j
                = ‖v‖⁻¹ ^ 2 * ∑ i, ∑ j, v i * evalP P y x i j * v j := by
              simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, evalP, Matrix.map_apply]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [e] at this
            exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
        obtain ⟨c, hc, hcY⟩ := F3 (Yset θ) (fun y => eval y f)
          ((hconv f h1.1).subset (Set.subset_univ _) hYc) K hK u hu ybar hybY hslater ystar hyF.1 hopt
        obtain ⟨N, a, kk, ha, hkk, hceq⟩ := F2 K hK (F1 K hK) (u ybar) hslater c hc
        choose pp hpp hppeq using hkk
        let W : Fin N → Matrix (Fin m) (Fin m) ℝ := fun k => a k • vecMulVec (pp k).2 (pp k).2
        have hW : ∀ k, (W k).PosSemidef := fun k =>
          (by simpa using Matrix.posSemidef_vecMulVec_self_star (pp k).2 : (vecMulVec (pp k).2 (pp k).2).PosSemidef).smul (ha k)
        obtain ⟨Φ, hΦ⟩ := F4 N (fun k => (pp k).1) (fun k => (hpp k).1) W hW
        have hevs : ∀ (p : MvPolynomial (Fin n) ℝ) (S : Finset (Fin n →₀ ℕ)), p.support ⊆ S → ∀ x,
            eval x p = ∑ α ∈ S, coeff α p * eval x (monomial α (1:ℝ)) := by
          intro p S hS x
          conv_lhs => rw [p.as_sum, Finset.sum_subset hS (fun α _ hα => by
              rw [MvPolynomial.notMem_support_iff] at hα; simp [hα])]
          rw [map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          simp [eval_monomial]
        have hRz : ∀ F : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ),
            riesz Φ.moments F = ∑ k, ∑ i, ∑ j, W k j i * eval (pp k).1 (F i j) := by
          intro F
          have hsub : ∀ i j, (F i j).support ⊆ suppMat F := fun i j α hα =>
            Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hα⟩
          simp only [fun k i j => hevs (F i j) _ (hsub i j) (pp k).1]
          simp only [riesz, Matrix.trace, Matrix.diag, Matrix.mul_apply, coeffMat, Matrix.map_apply,
            PSDMatMeasure.moments, Matrix.of_apply, hΦ, Finset.mul_sum, Finset.sum_mul]
          calc _ = ∑ i, ∑ j, ∑ k, ∑ α ∈ suppMat F,
                coeff α (F i j) * (W k j i * eval (pp k).1 (monomial α (1:ℝ))) := by
                  rw [Finset.sum_comm (s := suppMat F)]; refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm (s := suppMat F)]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm (s := suppMat F)]
            _ = _ := by
                  symm
                  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => by ring
        have hR : ∀ y, eval y (rieszP Φ.moments P) = c ⬝ᵥ u y := by
          intro y
          calc eval y (rieszP Φ.moments P)
              = ∑ k, ∑ i, ∑ j, W k j i * eval (Sum.elim y (pp k).1) (P i j) := by
                simp only [hPev, rieszP, map_sum, hRz, eval_monomial, one_mul, Finset.mul_sum,
                  Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
            _ = ∑ k, a k * (kk k ⬝ᵥ u y) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← hppeq k, hku, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [W, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
                ring
            _ = c ⬝ᵥ u y := by
                rw [hceq, sum_dotProduct]
                simp [smul_dotProduct]
        apply le_sSup
        refine ⟨fstar f θ P G, Φ, fun y hy => ?_, rfl⟩
        have := hcY y hy
        have e : eval y (f - C (fstar f θ P G) - rieszP Φ.moments P)
            = eval y f - fstar f θ P G - eval y (rieszP Φ.moments P) := by
          rw [map_sub, map_sub, eval_C]
        rw [e, hR y, hfs]
        linarith
      exact ⟨le_antisymm hC hD, le_antisymm hA hB⟩)
