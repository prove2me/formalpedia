-- Prove2me | solution 1 for DeepONetError.optimal_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T20:10:52.874203+00:00
-- url     : https://prove2.me/submissions/2aa3c9e7-5455-40c6-87d6-2340e8a12920

import Mathlib
import Definitions.hex_fb.hex_8e.Def_DeepONetError_Basic

open MeasureTheory

namespace DeepONetError

theorem _root_.solution {n p : ℕ} {U : Set (Fin n → ℝ)}
    [MeasurableSpace (L2 U)] [BorelSpace (L2 U)]
    {X : Type*} [MeasurableSpace X] (mu : Measure X) [IsProbabilityMeasure mu]
    (G : X → L2 U) (hG : Measurable G) (hG2 : (∫⁻ u, ‖G u‖ₑ ^ 2 ∂mu) < ⊤)
    (lam : ℕ → ℝ) (phi : ℕ → L2 U) (hspec : IsSpectralDecomp (covOp (mu.map G)) lam phi) :
    (∀ (tau : Fin (p + 1) → L2 U) (Proj : L2 U → EuclideanSpace ℝ (Fin p)), Measurable Proj →
      recErr (mu.map G) (trunkRec (optTrunk (mu.map G) phi))
          (fun v => WithLp.toLp 2 (fun k : Fin p => inner ℝ (v - mean (mu.map G)) (phi k))) ≤
        recErr (mu.map G) (trunkRec tau) Proj) ∧
    (∑' k, ENNReal.ofReal (lam (k + p))) ^ ((1 : ℝ) / 2) ≤
      recErr (mu.map G) (trunkRec (optTrunk (mu.map G) phi))
        (fun v => WithLp.toLp 2 (fun k : Fin p => inner ℝ (v - mean (mu.map G)) (phi k))) := by
  classical
  let ν := mu.map G
  have hν : IsP2 ν := by
    refine ⟨Measure.isProbabilityMeasure_map hG.aemeasurable, ?_⟩
    change (∫⁻ v, ‖v‖ₑ ^ 2 ∂mu.map G) < ⊤
    rw [lintegral_map (by fun_prop) hG]
    exact hG2
  let c (v : L2 U) : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun k => inner ℝ (v - mean ν) (phi k))
  have hres (v : L2 U) : trunkRec (optTrunk ν phi) (c v) - v =
      (∑ k : Fin p, inner ℝ (v - mean ν) (phi k) • phi k) - (v - mean ν) := by
    simp [trunkRec, optTrunk, c]
    <;> abel
  have horth (v : L2 U) (j : Fin p) :
      inner ℝ (trunkRec (optTrunk ν phi) (c v) - v) (phi j) = 0 := by
    rw [hres, inner_sub_left, sum_inner]
    simp [real_inner_smul_left, orthonormal_iff_ite.mp hspec.1, mul_ite, Fin.val_inj]
  have linear {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
      (nu : Measure H) (hnu : IsP2 nu) (phi : ℕ → H)
      (hspec : IsSpectralDecomp (uncovOp nu) lam phi) :
      let V := Submodule.span ℝ (Set.range fun i : Fin p => phi i)
      projErr nu (V : Set H) = (∑' k, ENNReal.ofReal (lam (k+p))) ∧
      ∀ (W : Submodule ℝ H) [Module.Finite ℝ W], Module.finrank ℝ W ≤ p →
        projErr nu (V : Set H) ≤ projErr nu (W : Set H) := by
    have heig (i : ℕ) : uncovOp nu (phi i) = lam i • phi i := by
      have hs := (hspec.2.2 (phi i)).tsum_eq.symm
      rw [hs]
      simp [orthonormal_iff_ite.mp hspec.1, mul_ite, ite_smul]
    let V := Submodule.span ℝ (Set.range (fun i : Fin p => phi i))
    have hnorm : Integrable (fun v : H => ‖v‖ ^ 2) nu := by
      refine ⟨by fun_prop, ?_⟩
      simpa [hasFiniteIntegral_iff_enorm, enorm_pow] using hnu.2
    have henergy (i : ℕ) : (∫ v, (inner ℝ v (phi i)) ^ 2 ∂nu) = lam i := by
      have hint : Integrable (fun v : H => inner ℝ v (phi i) • v) nu := by
        apply hnorm.mono' (by fun_prop)
        filter_upwards with v
        rw [norm_smul, Real.norm_eq_abs, pow_two]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
        simpa [hspec.1.norm_eq_one i] using abs_real_inner_le_norm v (phi i)
      calc
        _ = ∫ v, inner ℝ (phi i) (inner ℝ v (phi i) • v) ∂nu := by
          congr 1
          ext v
          rw [real_inner_smul_right, real_inner_comm (phi i) v, pow_two]
        _ = inner ℝ (phi i) (uncovOp nu (phi i)) := integral_inner hint _
        _ = lam i := by simp [heig, real_inner_smul_right, hspec.1.norm_eq_one]
    have hnonneg (i : ℕ) : 0 ≤ lam i := by
      rw [← henergy i]
      exact integral_nonneg fun v => sq_nonneg _
    have hcoeff (i : ℕ) : Integrable (fun v : H => (inner ℝ v (phi i)) ^ 2) nu := by
      apply hnorm.mono' (by fun_prop)
      filter_upwards with v
      have hle : |inner ℝ v (phi i)| ≤ ‖v‖ := by
        simpa [hspec.1.norm_eq_one] using abs_real_inner_le_norm v (phi i)
      simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hsum (s : Finset ℕ) : ∑ k ∈ s, lam k ≤ ∫ v, ‖v‖ ^ 2 ∂nu := by
      simp_rw [← henergy]
      rw [← integral_finsetSum s (fun i _ => hcoeff i)]
      apply integral_mono (integrable_finsetSum _ (fun i _ => hcoeff i)) hnorm
      intro v
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm v] using
        (hspec.1.sum_inner_products_le (s := s) v)
    have hlamSummable : Summable lam := summable_of_sum_le hnonneg hsum
    have hunit (x : H) (hx : ‖x‖ ≤ 1) :
        (∫⁻ v, ENNReal.ofReal (inner ℝ v x ^ 2) ∂nu) =
          ∑' k, ENNReal.ofReal (lam k) * ENNReal.ofReal (inner ℝ (phi k) x ^ 2) := by
      have hab (v : H) : |inner ℝ v x| ≤ ‖v‖ := by
        simpa using (abs_real_inner_le_norm v x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg v))
      have hi : Integrable (fun v : H => inner ℝ v x • v) nu := by
        apply hnorm.mono' (by fun_prop)
        filter_upwards with v
        rw [norm_smul, Real.norm_eq_abs, pow_two]
        exact mul_le_mul_of_nonneg_right (hab v) (norm_nonneg _)
      have hi2 : Integrable (fun v : H => inner ℝ v x ^ 2) nu := by
        apply hnorm.mono' (by fun_prop)
        filter_upwards with v
        simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hab v) 2
      have hm : (∫ v, inner ℝ v x ^ 2 ∂nu) = inner ℝ x (uncovOp nu x) := by
        calc
          _ = ∫ v, inner ℝ x (inner ℝ v x • v) ∂nu := by
            congr 1
            ext v
            simp [real_inner_smul_right, real_inner_comm x v, pow_two]
          _ = _ := integral_inner hi x
      have hs : HasSum (fun k => lam k * inner ℝ (phi k) x ^ 2) (inner ℝ x (uncovOp nu x)) := by
        simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm x, pow_two, mul_assoc]
          using (innerSL ℝ x).hasSum (hspec.2.2 x)
      rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ => sq_nonneg _), hm,
        ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnonneg k) (sq_nonneg _)) hs.summable]
      exact tsum_congr fun k => ENNReal.ofReal_mul (hnonneg k)
    obtain ⟨J, b, _⟩ := exists_hilbertBasis ℝ H
    haveI : Countable J := by
      apply Set.countable_univ_iff.mp
      have hd : (Set.univ : Set J).PairwiseDisjoint (fun j => Metric.ball (b j) (1/2)) := by
        intro i _ j _ hij
        apply Metric.ball_disjoint_ball
        have hh := norm_sub_sq_real (b i) (b j)
        rw [b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j, b.orthonormal.2 hij] at hh
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (b i - b j)]
      exact hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
        (fun _ _ => Metric.nonempty_ball.mpr (by norm_num))
    have hparse (v : H) : (∑' j, ENNReal.ofReal (inner ℝ v (b j) ^ 2)) = ENNReal.ofReal (‖v‖ ^ 2) := by
      have hs : HasSum (fun j => inner ℝ v (b j) ^ 2) (‖v‖ ^ 2) := by
        simpa [pow_two, real_inner_comm (b _) v, real_inner_self_eq_norm_sq, sq] using b.hasSum_inner_mul_inner v v
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hs.summable, hs.tsum_eq]
    have hproject (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
        (∫⁻ v, ENNReal.ofReal (‖U.starProjection v‖ ^ 2) ∂nu) =
          ∑' k, ENNReal.ofReal (lam k) * ENNReal.ofReal (‖U.starProjection (phi k)‖ ^ 2) := by
      simp_rw [← hparse, U.inner_starProjection_left_eq_right]
      rw [lintegral_tsum (fun j => by fun_prop)]
      have hu (j : J) : ‖U.starProjection (b j)‖ ≤ 1 :=
        (U.norm_starProjection_apply_le _).trans (b.orthonormal.norm_eq_one _).le
      simp_rw [hunit _ (hu _)]
      rw [ENNReal.tsum_comm]
      simp_rw [ENNReal.tsum_mul_left]
    have herr (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
        projErr nu (U : Set H) = ∑' k, ENNReal.ofReal (lam k) *
          ENNReal.ofReal (‖Uᗮ.starProjection (phi k)‖ ^ 2) := by
      rw [← hproject]
      apply lintegral_congr
      intro v
      have hd : Metric.infDist v (U : Set H) = ‖v - U.starProjection v‖ := by
        simp only [Metric.infDist_eq_iInf, dist_eq_norm, Submodule.starProjection_minimal]
        rfl
      have hf := Metric.infEDist_ne_top (x := v) (show (U : Set H).Nonempty from ⟨0, U.zero_mem⟩)
      rw [← ENNReal.ofReal_toReal hf, ← Metric.infDist, hd, ← ENNReal.ofReal_pow (norm_nonneg _)]
      simp [Submodule.starProjection_orthogonal]
    haveI : Module.Finite ℝ V := Module.Finite.span_of_finite _ (Set.finite_range _)
    have hfirst (k : ℕ) (hk : k < p) : phi k ∈ V :=
      Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
    have hlast (k : ℕ) (hk : p ≤ k) : phi k ∈ Vᗮ := by
      have hle : V ≤ (ℝ ∙ phi k)ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        exact hspec.1.2 (by omega : k ≠ i.val)
      exact (Submodule.mem_orthogonal _ _).mpr fun x hx =>
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hx))
    have htail : projErr nu (V : Set H) = ∑' k, ENNReal.ofReal (lam (k+p)) := by
      let f (k : ℕ) := ENNReal.ofReal (lam k) * ENNReal.ofReal (‖Vᗮ.starProjection (phi k)‖ ^ 2)
      rw [herr V]
      change ∑' k, f k = _
      refine (Summable.sum_add_tsum_nat_add' (f := f) (k := p) ENNReal.summable).symm.trans ?_
      have hz (i : ℕ) (hi : i ∈ Finset.range p) : Vᗮ.starProjection (phi i) = 0 := by
        simp [Submodule.starProjection_orthogonal, V.starProjection_eq_self_iff.mpr (hfirst i (Finset.mem_range.mp hi))]
      rw [Finset.sum_eq_zero (fun i hi => by dsimp only [f]; rw [hz i hi]; simp), zero_add]
      apply tsum_congr
      intro k
      dsimp only [f]
      rw [Vᗮ.starProjection_eq_self_iff.mpr (hlast (k+p) (by omega)), hspec.1.norm_eq_one]
      simp
    have hbudget (U : Submodule ℝ H) [Module.Finite ℝ U] (s : Finset ℕ) :
        ∑ k ∈ s, ‖U.starProjection (phi k)‖ ^ 2 ≤ Module.finrank ℝ U := by
      let e := stdOrthonormalBasis ℝ U
      have hrow (k : ℕ) : ‖U.starProjection (phi k)‖ ^ 2 =
          ∑ i, inner ℝ (phi k) (e i : H) ^ 2 := by
        change ‖U.orthogonalProjectionOnto (phi k)‖ ^ 2 = _
        rw [← e.sum_sq_inner_right]
        exact Finset.sum_congr rfl fun i _ => by
          rw [U.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]
      simp_rw [hrow]
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Fin (Module.finrank ℝ U), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi : ‖(e i : H)‖ = 1 := e.orthonormal.norm_eq_one i
          simpa [Real.norm_eq_abs, sq_abs, hi] using hspec.1.sum_inner_products_le (s := s) (e i : H)
        _ = _ := by simp
    have hbest (U : Submodule ℝ H) [Module.Finite ℝ U] (hd : Module.finrank ℝ U ≤ p) :
        projErr nu (V : Set H) ≤ projErr nu (U : Set H) := by
      let a (k : ℕ) := ‖U.starProjection (phi k)‖ ^ 2
      let r (k : ℕ) := ‖Uᗮ.starProjection (phi k)‖ ^ 2
      let c := lam (p-1)
      have ha (k : ℕ) : 0 ≤ a k := sq_nonneg _
      have hr (k : ℕ) : 0 ≤ r k := sq_nonneg _
      have har (k : ℕ) : a k + r k = 1 := by
        simpa [a,r,hspec.1.norm_eq_one] using (U.norm_sq_eq_add_norm_sq_starProjection (phi k)).symm
      have hbound (s : Finset ℕ) : ∑ k ∈ s, a k ≤ p := (hbudget U s).trans (by exact_mod_cast hd)
      have sa := summable_of_sum_le ha hbound
      have sb : Summable (fun k => lam k * r k) := hlamSummable.of_nonneg_of_le
        (fun k => mul_nonneg (hnonneg k) (hr k)) (fun k => by simpa using mul_le_mul_of_nonneg_left (show r k ≤ 1 by linarith [har k, ha k]) (hnonneg k))
      have sata := (summable_nat_add_iff p).2 sa
      have slta := (summable_nat_add_iff p).2 hlamSummable
      have srta := (summable_nat_add_iff p).2 sb
      have hb : ∑' k, a (k+p) ≤ ∑ k ∈ Finset.range p, r k := by
        have ht := sa.tsum_le_of_sum_le hbound
        rw [← sa.sum_add_tsum_nat_add p] at ht
        have hsumar : (∑ k ∈ Finset.range p, a k) + ∑ k ∈ Finset.range p, r k = p := by
          rw [← Finset.sum_add_distrib]
          simp [har]
        linarith
      have hhead : c * ∑ k ∈ Finset.range p, r k ≤ ∑ k ∈ Finset.range p, lam k * r k := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (hspec.2.1 (by have := Finset.mem_range.mp hk; omega)) (hr k)
      have htcomp : ∑' k, lam (k+p) ≤ (∑' k, lam (k+p) * r (k+p)) + c * ∑' k, a (k+p) := by
        rw [← sata.tsum_mul_left, ← srta.tsum_add (sata.mul_left c)]
        apply slta.tsum_le_tsum _ (srta.add (sata.mul_left c))
        intro k
        have hl : lam (k+p) ≤ c := hspec.2.1 (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr hl) (ha (k+p)),
          congrArg (fun z : ℝ => lam (k+p) * z) (har (k+p))]
      have hreal : ∑' k, lam (k+p) ≤ ∑' k, lam k * r k := by
        rw [← sb.sum_add_tsum_nat_add p]
        linarith [mul_le_mul_of_nonneg_left hb (hnonneg (p-1))]
      rw [htail, herr U]
      convert ENNReal.ofReal_le_ofReal hreal using 1 <;>
        simp only [ENNReal.ofReal_tsum_of_nonneg (fun k => hnonneg (k+p)) slta,
          ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnonneg k) (hr k)) sb,
          ENNReal.ofReal_mul (hnonneg _), r]
    exact ⟨htail, fun W _ => hbest W⟩
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SecondCountableTopology (L2 U) := inferInstance
  letI : IsProbabilityMeasure ν := hν.1
  let t := fun x : (L2 U) => x - mean ν
  let μ := ν.map t
  have ht : Measurable t := measurable_id.sub measurable_const
  have hid : MemLp (fun x : (L2 U) => x) 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
    refine ⟨by fun_prop, ?_⟩
    simpa [hasFiniteIntegral_iff_enorm, enorm_pow] using hν.2
  have ht2 : MemLp t 2 ν := hid.sub (memLp_const _)
  have hμ : IsP2 μ := by
    refine ⟨Measure.isProbabilityMeasure_map ht.aemeasurable, ?_⟩
    rw [show μ = ν.map t from rfl, lintegral_map (by fun_prop) ht]
    simpa [hasFiniteIntegral_iff_enorm, enorm_pow] using
      (ht2.integrable_norm_pow' (p := 2)).hasFiniteIntegral
  have hcov : uncovOp μ = covOp ν := by
    funext w
    exact integral_map ht.aemeasurable (by fun_prop)
  have herrmap (T : Submodule ℝ (L2 U)) : projErr μ (T : Set (L2 U)) =
      ∫⁻ v, Metric.infEDist (t v) (T : Set (L2 U)) ^ 2 ∂ν :=
    lintegral_map (Metric.continuous_infEDist.measurable.pow_const _) ht
  have hzero : ∫ v, t v ∂ν = 0 := by
    dsimp [t]
    rw [integral_sub (hid.integrable (by norm_num)) (integrable_const _)]
    simp [mean]
  have hvar (f : (L2 U) → (L2 U)) (hf : MemLp f 2 ν) (hz : ∫ v, f v ∂ν = 0) (b : (L2 U)) :
      (∫ v, ‖b + f v‖ ^ 2 ∂ν) = ‖b‖ ^ 2 + ∫ v, ‖f v‖ ^ 2 ∂ν := by
    have hi := hf.integrable (by norm_num)
    have hj : Integrable (fun x => inner ℝ b (f x)) ν :=
      (innerSL ℝ b).integrable_comp hi
    simp_rw [norm_add_sq_real]
    have hk : Integrable (fun x => ‖b‖ ^ 2 + 2 * inner ℝ b (f x)) ν := (integrable_const _).add (hj.const_mul 2)
    rw [integral_add hk (hf.integrable_norm_pow' (p := 2)),
      integral_add (integrable_const (‖b‖ ^ 2)) (hj.const_mul 2), integral_const_mul, integral_inner hi, hz]
    simp
  have hE (f : (L2 U) → (L2 U)) (hf : MemLp f 2 ν) :
      (∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂ν) := by
    simpa [ENNReal.ofReal_pow (norm_nonneg _)] using
      (ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow' (p := 2))
        (ae_of_all _ fun x => sq_nonneg ‖f x‖)).symm
  have hdir (T : Submodule ℝ (L2 U)) [T.HasOrthogonalProjection] (x : (L2 U)) :
      Metric.infEDist x (T : Set (L2 U)) = ‖Tᗮ.starProjection x‖ₑ := by
    have hd : Metric.infDist x (T : Set (L2 U)) = ‖x - T.starProjection x‖ := by
      simp only [Metric.infDist_eq_iInf, dist_eq_norm, Submodule.starProjection_minimal]
      rfl
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top (x := x) ⟨0, T.zero_mem⟩),
      ← Metric.infDist, hd]
    simp [Submodule.starProjection_orthogonal]
  let V := Submodule.span ℝ (Set.range fun i : Fin p => phi i)
  haveI : Module.Finite ℝ V := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨htail,hbest⟩ := linear μ hμ phi (hcov.symm ▸ hspec)
  have hopt : (∫⁻ v, ‖trunkRec (optTrunk ν phi) (c v) - v‖ₑ ^ 2 ∂ν) = projErr μ (V : Set (L2 U)) := by
    rw [herrmap]
    apply lintegral_congr
    intro v
    let y := ∑ k : Fin p, inner ℝ (t v) (phi k) • phi k
    have hy : y ∈ V := V.sum_mem fun k _ => V.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
    have he : y = V.starProjection (t v) := by
      symm
      apply Submodule.eq_starProjection_of_mem_orthogonal hy
      apply (Submodule.mem_orthogonal _ _).mpr
      intro w hw
      have hin : V ≤ (ℝ ∙ (t v - y))ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k,rfl⟩
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        rw [← neg_sub y, inner_neg_left]
        exact neg_eq_zero.mpr ((hres v) ▸ horth v k)
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hin hw)
    rw [hres, hdir]
    change ‖y - t v‖ₑ ^ 2 = _
    rw [he, Submodule.starProjection_orthogonal, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ← neg_sub (t v), enorm_neg]
  constructor
  · intro tau P _
    let W := Submodule.span ℝ (Set.range fun i : Fin p => tau i.succ)
    haveI : Module.Finite ℝ W := Module.Finite.span_of_finite _ (Set.finite_range _)
    have hd : Module.finrank ℝ W ≤ p := by
      simpa [W, Set.finrank] using (finrank_range_le_card (R := ℝ) (fun i : Fin p => tau i.succ))
    let Q := Wᗮ.starProjection
    let b := Q (mean ν - tau 0)
    have hf : MemLp (fun x => Q (t x)) 2 ν := Q.comp_memLp' ht2
    have hz : (∫ v, Q (t v) ∂ν) = 0 := by
      rw [Q.integral_comp_comm (ht2.integrable (by norm_num)), hzero, map_zero]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    refine hopt.le.trans ((hbest W hd).trans ?_)
    rw [herrmap]
    simp_rw [hdir]
    calc
      _ ≤ ∫⁻ v, ‖b + Q (t v)‖ₑ ^ 2 ∂ν := by
        rw [hE _ hf, hE (fun x => b + Q (t x)) ((memLp_const b).add hf), hvar _ hf hz]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))
      _ ≤ _ := by
        apply lintegral_mono
        intro v
        let w := ∑ k : Fin p, P v k • tau k.succ
        have hw : w ∈ W := W.sum_mem fun k _ => W.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
        have hqw : Q w = 0 := by simp [Q, Submodule.starProjection_orthogonal,
          W.starProjection_eq_self_iff.mpr hw]
        have he : b + Q (t v) = Q (v - trunkRec tau (P v)) := by
          change Q (mean ν - tau 0) + Q (v - mean ν) = Q (v - (tau 0 + w))
          rw [← map_add, show mean ν - tau 0 + (v - mean ν) = v - tau 0 by abel,
            ← sub_sub, map_sub Q (v - tau 0) w, hqw, sub_zero]
        change ‖b + Q (t v)‖ₑ ^ 2 ≤ ‖trunkRec tau (P v) - v‖ₑ ^ 2
        rw [he, ← neg_sub (trunkRec tau (P v)) v, map_neg, enorm_neg]
        apply pow_le_pow_left' _ 2
        simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (Wᗮ.norm_starProjection_apply_le (trunkRec tau (P v) - v))
  · apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact (hopt.trans htail).ge

end DeepONetError
