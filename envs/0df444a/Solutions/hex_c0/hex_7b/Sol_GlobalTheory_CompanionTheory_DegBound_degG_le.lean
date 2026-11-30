-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegBound.degG_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:07:27.461615+00:00
-- url     : https://prove2.me/submissions/908e5020-3baf-49c2-8495-8b0948ffe94d

import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound

theorem aux_ultra {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    IsUltrametricDist (w.adicCompletion E) := by
  first
    | infer_instance
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => Valued.toNormedField.norm_add_le_max_norm _ _ x y
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => IsUltrametricDist.norm_add_le_max x y

section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}

theorem aux_szsq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : sz X ^ 2 ≤ ⨆ p : Fin n × Fin n, ‖X p.1 p.2‖ ^ 2 := by
  have h0 : 0 ≤ ⨆ p : Fin n × Fin n, ‖X p.1 p.2‖ ^ 2 := Real.iSup_nonneg fun _ => sq_nonneg _
  have h1 : sz X ≤ Real.sqrt (⨆ p : Fin n × Fin n, ‖X p.1 p.2‖ ^ 2) := by
    unfold PositivityTheory.Rg.BcB.D1.sz
    refine Real.iSup_le (fun p => ?_) (Real.sqrt_nonneg _)
    refine Real.le_sqrt_of_sq_le ?_
    exact le_ciSup (f := fun q : Fin n × Fin n => ‖X q.1 q.2‖ ^ 2) (Set.finite_range _).bddAbove p
  have h2 : 0 ≤ sz X := Real.iSup_nonneg fun _ => norm_nonneg _
  have := pow_le_pow_left₀ h2 h1 2
  rwa [Real.sq_sqrt h0] at this

theorem aux_szrows {K ι ι' κ : Type} [NormedField K] [Finite ι] [Finite κ] (X : Matrix ι κ K) (s : ι' → ι) :
    sz (X.submatrix s id) ≤ sz X := by
  have h2 : 0 ≤ sz X := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun p => ?_) h2
  exact le_ciSup (f := fun q : ι × κ => ‖X q.1 q.2‖) (Set.finite_range _).bddAbove (s p.1, p.2)

theorem aux_sz0 {K ι κ : Type} [NormedField K] (X : Matrix ι κ K) : 0 ≤ sz X :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem aux_nf0 {K ι κ : Type} [NormedField K] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ K) : 0 ≤ nF X :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem aux_one (w : HeightOneSpectrum (𝓞 E)) (hF : MulF) :
    nF (1 : Matrix (Fin k) (Fin k) (w.adicCompletion E)) = 1 := by
  haveI := aux_ultra w
  have := (hF (w.adicCompletion E) (Fin k) (Fin k) (Fin k) 1).2.2 1
  rw [this, Matrix.det_one, norm_one]

theorem aux_nlfin (hF : MulF) (x : GA E n) (w : HeightOneSpectrum (𝓞 E)) (A : Matrix (Fin n) (Fin k) (Ad E))
    (s : Fin k → Fin n) (hY : x.val.submatrix s id * A = 1) (hk : k ≤ n) :
    -Real.log (nF (A.map (cW w))) ≤ n * Real.posLog (sz (x.val.map (cW w))) := by
  haveI := aux_ultra w
  set g := (x.val.map (cW w)).submatrix s id with hg
  have e : g * A.map (cW w) = 1 := by
    have h := congrArg (fun M => M.map (cW w)) hY
    simp only [Matrix.map_mul] at h
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have h1 := (hF (w.adicCompletion E) (Fin n) (Fin k) (Fin k) (A.map (cW w))).1 g
  rw [e, aux_one w hF, Fintype.card_fin] at h1
  set N := nF (A.map (cW w)) with hN
  set S := sz (x.val.map (cW w)) with hS
  have gS : sz g ≤ S := aux_szrows _ s
  have h2 : (1:ℝ) ≤ S ^ k * N :=
    h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (aux_sz0 _) gS k) (aux_nf0 _))
  have N0 : N ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; linarith
  have Sk : S ^ k ≠ 0 := by
    intro h; rw [h, zero_mul] at h2; linarith
  have h3 := Real.log_nonneg h2
  rw [Real.log_mul Sk N0, Real.log_pow] at h3
  have h4 : Real.log S ≤ Real.posLog S := le_max_right _ _
  have h5 : (k:ℝ) * Real.log S ≤ n * Real.posLog S :=
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) Real.posLog_nonneg)
  linarith

theorem aux_nlinf (hI : MulI) (x : GA E n) (v : InfinitePlace E) (A : Matrix (Fin n) (Fin k) (Ad E))
    (s : Fin k → Fin n) (hY : x.val.submatrix s id * A = 1) (hk : k ≤ n) :
    -Real.log (nI (A.map (cV v))) ≤
      n * (Real.posLog ((n : ℝ) * n) + Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2)) := by
  set g := (x.val.map (cV v)).submatrix s id with hg
  have e : g * A.map (cV v) = 1 := by
    have h := congrArg (fun M => M.map (cV v)) hY
    simp only [Matrix.map_mul] at h
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have h1 := (hI (Fin n) (Fin k) (Fin k) (A.map (cV v))).1 g
  have one : nI (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
    have := (hI (Fin k) (Fin k) (Fin k) 1).2.2 1
    rw [this, Matrix.det_one, norm_one, one_pow]
  rw [e, one, Fintype.card_fin, Fintype.card_fin] at h1
  set N := nI (A.map (cV v)) with hN
  set T := ⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2 with hT
  have T0 : 0 ≤ T := Real.iSup_nonneg fun _ => sq_nonneg _
  have gT : sz g ^ 2 ≤ T :=
    (pow_le_pow_left₀ (aux_sz0 _) (aux_szrows (x.val.map (cV v)) s) 2).trans (aux_szsq (x.val.map (cV v)))
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have base : (n:ℝ) * k * sz g ^ 2 ≤ ((n:ℝ) * n) * T :=
    mul_le_mul (mul_le_mul_of_nonneg_left hkn' (Nat.cast_nonneg _)) gT (sq_nonneg _) (by positivity)
  have b0 : 0 ≤ (n:ℝ) * k * sz g ^ 2 := by positivity
  have N0' : 0 ≤ N := by
    by_contra h
    have : ((n:ℝ) * k * sz g ^ 2) ^ k * N ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg b0 _) (le_of_lt (not_le.mp h))
    linarith
  have h2 : (1:ℝ) ≤ (((n:ℝ) * n) * T) ^ k * N :=
    h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b0 base k) N0')
  set S := ((n:ℝ) * n) * T with hS
  have N0 : N ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; linarith
  have Sk : S ^ k ≠ 0 := by
    intro h; rw [h, zero_mul] at h2; linarith
  have h3 := Real.log_nonneg h2
  rw [Real.log_mul Sk N0, Real.log_pow] at h3
  have h4 : Real.log S ≤ Real.posLog ((n:ℝ) * n) + Real.posLog T :=
    (le_max_right _ _ : Real.log S ≤ Real.posLog S).trans Real.posLog_mul
  have h5 : (k:ℝ) * Real.log S ≤ n * (Real.posLog ((n:ℝ) * n) + Real.posLog T) :=
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hkn' (add_nonneg Real.posLog_nonneg Real.posLog_nonneg))
  linarith

theorem aux_nfle (hF : MulF) (w : HeightOneSpectrum (𝓞 E)) (g : Matrix (Fin n) (Fin n) (Ad E))
    (hg : ∀ i j, ‖cW w (g i j)‖ ≤ 1) (B : Matrix (Fin n) (Fin k) (Ad E)) :
    nF ((g * B).map (cW w)) ≤ nF (B.map (cW w)) := by
  haveI := aux_ultra w
  rw [Matrix.map_mul]
  refine ((hF (w.adicCompletion E) (Fin n) (Fin n) (Fin k) (B.map (cW w))).1 (g.map (cW w))).trans ?_
  have h1 : sz (g.map (cW w)) ≤ 1 := Real.iSup_le (fun p => hg p.1 p.2) zero_le_one
  calc sz (g.map (cW w)) ^ Fintype.card (Fin k) * nF (B.map (cW w)) ≤ 1 * nF (B.map (cW w)) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (aux_sz0 _) h1) (aux_nf0 _)
    _ = _ := one_mul _
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
theorem _root_.solution (hF : MulF) (hI : MulI) (hW : WedgeI) (hS : SzFin) (hFS : FinSupp) (x : GA E n)
    (M : Matrix (Fin n) (Fin k) E) (s : Fin k → Fin n) (hs : M.submatrix s id = 1) (hk : k ≤ n) :
    degG x M ≤ n * (Fintype.card (InfinitePlace E) * Real.posLog ((n : ℝ) * n) + logSizeM x.val)  := by
  set A : Matrix (Fin n) (Fin k) (Ad E) := (x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E)) with hA
  have hY : x.val.submatrix s id * A = 1 := by
    have h1 : x.val * A = M.map (algebraMap E (Ad E)) := by
      rw [hA, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    have h2 : x.val.submatrix s id * A = (x.val * A).submatrix s id := rfl
    rw [h2, h1]
    show (M.submatrix s id).map (algebraMap E (Ad E)) = 1
    rw [hs]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨i1, f1, s1⟩ := hFS E (Fin n) (Fin k) A _ hY
  have hv := fun v => aux_nlinf hI x v A s hY hk
  have hw := fun w => aux_nlfin hF x w A s hY hk
  have sA : (Function.support fun w => Real.log (nF (A.map (cW w)))).Finite := by
    refine s1.subset fun w hw' => ?_
    intro e
    exact hw' (by show Real.log (nF (A.map (cW w))) = 0; rw [e, Real.log_one])
  have sP : (Function.support fun w => Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (x.val p.1 p.2)‖)).Finite := by
    refine (hS E (Fin n) (Fin n) x.val).subset fun w hw' => ?_
    by_contra c
    apply hw'
    have c1 : sz (x.val.map (cW w)) ≤ 1 := not_lt.mp c
    show Real.posLog (sz (x.val.map (cW w))) = 0
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (aux_sz0 _)]
    exact c1
  have snP : (Function.support fun w => (n:ℝ) * Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (x.val p.1 p.2)‖)).Finite :=
    sP.subset fun w hw' => right_ne_zero_of_mul hw'
  have sN : (Function.support fun w => -Real.log (nF (A.map (cW w)))).Finite := by
    refine sA.subset fun w hw' => ?_
    exact neg_ne_zero.mp hw'
  have s2 : (∑ᶠ w, -Real.log (nF (A.map (cW w))))
      ≤ ∑ᶠ w, (n:ℝ) * Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (x.val p.1 p.2)‖) := by
    classical
    set T := sN.toFinset ∪ snP.toFinset with hT
    rw [finsum_eq_sum_of_support_subset _ (s := T) (by
        intro w hw'; rw [hT, Finset.coe_union]; left; simpa using hw'),
      finsum_eq_sum_of_support_subset _ (s := T) (by
        intro w hw'; rw [hT, Finset.coe_union]; right; simpa using hw')]
    exact Finset.sum_le_sum fun w _ => hw w
  rw [finsum_neg_distrib, ← mul_finsum] at s2
  have s1' := Finset.sum_le_sum (s := Finset.univ) (fun v (_ : v ∈ Finset.univ) => hv v)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s1'
  unfold PositivityTheory.Rg.BcB.D1.degG PositivityTheory.Rg.BcB.logSizeM
  rw [← hA]
  linarith

