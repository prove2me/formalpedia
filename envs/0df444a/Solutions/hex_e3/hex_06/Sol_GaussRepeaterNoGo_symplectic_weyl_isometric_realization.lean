-- Prove2me | solution 1 for GaussRepeaterNoGo.symplectic_weyl_isometric_realization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:36:36.992114+00:00
-- url     : https://prove2.me/submissions/d525ced8-564f-4f29-b8d2-65485445ad08

import Mathlib
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic
import Definitions.hex_a9.hex_54.Def_BosonicLearn_husimiQ
import Theorems.hex_da.hex_9f.Thm_BosonicLearn_husimi_fourier
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_c8.hex_a4.Thm_BosonicLearn_effect_trace_pairing
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Theorems.hex_f7.hex_db.Thm_GaussRepeaterNoGo_fock_weyl_operator_action
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)


namespace GaussRepeaterNoGo.SymplecticCorrection

/-- A dense orbit and another orbit with its Gram kernel determine an isometric intertwiner.
The common scalar action is the phase in the Weyl relation when the orbits consist of
Weyl displacements of the vacuum and a symplectically transformed vacuum. -/
theorem isometric_intertwiner_of_dense_gram {ι J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f g : ι → H) (hd : Dense (Submodule.span ℂ (Set.range f) : Set H))
    (hGram : ∀ i k, inner ℂ (f i) (f k) = inner ℂ (g i) (g k))
    (A B : J → H →L[ℂ] H) (shift : J → ι → ι) (phase : J → ι → ℂ)
    (hA : ∀ j i, A j (f i) = phase j i • f (shift j i))
    (hB : ∀ j i, B j (g i) = phase j i • g (shift j i)) :
    ∃ U : H →ₗᵢ[ℂ] H, (∀ i, U (f i) = g i) ∧ ∀ j x, U (A j x) = B j (U x) := by
  classical
  let F := Finsupp.linearCombination ℂ f
  let G := Finsupp.linearCombination ℂ g
  have hFD : DenseRange F := by
    change Dense (LinearMap.range F : Set H)
    rwa [Finsupp.range_linearCombination]
  have hNorm (a : ι →₀ ℂ) : ‖G a‖ = ‖F a‖ := by
    have h : inner ℂ (G a) (G a) = inner ℂ (F a) (F a) := by
      simp only [F,G,Finsupp.linearCombination_apply,Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hGram]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    change ((‖G a‖ : ℝ) : ℂ)^2 = ((‖F a‖ : ℝ) : ℂ)^2 at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact_mod_cast h
  let T := G.extendOfNorm F
  have hTF (a : ι →₀ ℂ) : T (F a) = G a :=
    LinearMap.extendOfNorm_eq hFD ⟨1, fun b => by simp [hNorm b]⟩ a
  have hTN (x : H) : ‖T x‖ = ‖x‖ := by
    refine hFD.induction (fun x hx => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
    obtain ⟨a,rfl⟩ := hx
    rw [hTF,hNorm]
  let U : H →ₗᵢ[ℂ] H := ⟨T.toLinearMap,hTN⟩
  have hU (i : ι) : U (f i) = g i := by
    simpa [F,G,U] using hTF (Finsupp.single i 1)
  refine ⟨U,hU,fun j x => ?_⟩
  have hLin : (T.comp (A j)).toLinearMap.comp F = ((B j).comp T).toLinearMap.comp F := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      F, Finsupp.linearCombination_single, map_smul]
    change c • U (A j (f i)) = c • B j (U (f i))
    rw [hA, map_smul, hU, hU, hB]
  refine hFD.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
  obtain ⟨a,rfl⟩ := hy
  exact DFunLike.congr_fun hLin a

end GaussRepeaterNoGo.SymplecticCorrection

open Matrix
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo.SymplecticCorrection

noncomputable def numberBasis (I : Type) : HilbertBasis I ℂ (Hilbert I) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

private theorem numberBasis_apply {I : Type} [DecidableEq I] (i j : I) :
    numberBasis I i j = if j = i then 1 else 0 := by
  rw [← (numberBasis I).repr_symm_single i]
  change lp.single (E := fun _ : I => ℂ) 2 i (1 : ℂ) j = _
  simp [lp.single_apply,Pi.single_apply]

noncomputable def productDisplacement {I : Type} [Fintype I] (a : I → ℂ) :
    Matrix (Occupation I) (Occupation I) ℂ := fun u v => ∏ j, displacementMatrix (a j) (u j) (v j)

noncomputable def displacementPhase {I : Type} [Fintype I] (a b : I → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

theorem matrix_action_on_number {I : Type} [DecidableEq I] (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (hU : ∀ x i, HasSum (fun j => M i j * x j) (U x i)) (i j : I) :
    U (numberBasis I j) i = M i j := by
  have h := (hU (numberBasis I j) i).tsum_eq.symm
  rw [h, tsum_eq_single j]
  · simp [numberBasis_apply]
  · intro k hk
    simp [numberBasis_apply,hk]


end GaussRepeaterNoGo.SymplecticCorrection

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion rankOne)

namespace GaussRepeaterNoGo.SymplecticCorrection

/-- The trace pairing for a rank-one kernel recovers the corresponding vector expectation.
The adjoint identity allows use of the accepted trace pairing with the iterated sums in
exactly the order of the oscillator characteristic. -/
theorem rankOne_weyl_expectation {I J : Type} [Neg J]
    (M : J → Matrix I I ℂ) (W : J → Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hStar : ∀ a i j, star (M (-a) i j) = M a j i)
    (hInv : ∀ a x, W a (W (-a) x) = x)
    (hPairing : ∀ (a : J) (X : Matrix I I ℂ) (R : NuclearExpansion X),
      (∑' i, ∑' j, M a i j * X j i) = ∑' n, inner ℂ (R.right n) (W a (R.left n)))
    (a : J) (v : Hilbert I) :
    (∑' i, ∑' j, rankOne v i j * M a j i) = inner ℂ v (W a v) := by
  let f (n : ℕ) := if n = 0 then v else 0
  have hs : Summable (fun n => ‖f n‖ * ‖f n‖) := by
    apply (hasSum_ite_eq (0 : ℕ) (‖v‖ * ‖v‖)).summable.congr
    intro n
    by_cases hn : n = 0 <;> simp [f,hn]
  let R : NuclearExpansion (rankOne v) := ⟨f, f, hs, fun i j => by
    unfold rankOne
    symm
    rw [tsum_eq_single 0]
    · simp [f]
    · intro n hn
      simp [f,hn]⟩
  have hsum : (∑' n, inner ℂ (R.right n) (W (-a) (R.left n))) = inner ℂ v (W (-a) v) := by
    rw [tsum_eq_single 0]
    · simp [R,f]
    · intro n hn
      simp [R,f,hn]
  have h := congrArg star ((hPairing (-a) (rankOne v) R).trans hsum)
  have lhs (i j : I) : star (M (-a) i j * rankOne v j i) = rankOne v i j * M a j i := by
    rw [star_mul,hStar]
    congr 1
    simp [rankOne,star_mul]
  simp_rw [tsum_star,lhs] at h
  calc
    _ = _ := h
    _ = inner ℂ (W (-a) v) v := by
      exact inner_conj_symm _ _
    _ = _ := by rw [← (W a).inner_map_map, hInv]

end GaussRepeaterNoGo.SymplecticCorrection

open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo.SymplecticCorrection

theorem pureTraceClass {J : Type} (v : Hilbert J) : IsTraceClass (rankOne v) := by
  let s (n : ℕ) := if n=0 then v else 0
  have hs : Summable (fun n => ‖s n‖ * ‖s n‖) := by
    apply (hasSum_ite_eq (0 : ℕ) (‖v‖ * ‖v‖)).summable.congr
    intro n
    by_cases hn : n = 0 <;> simp [s,hn]
  refine ⟨⟨s,s,hs,fun i j => ?_⟩⟩
  unfold rankOne
  symm
  rw [tsum_eq_single 0]
  · simp [s]
  · intro n hn
    simp [s,hn]

theorem purePositive {J : Type} (v : Hilbert J) : IsPosOp (rankOne v) := by
  intro s z
  have hg : (∑ i ∈ s, ∑ j ∈ s, star (z i) * rankOne v i j * z j) =
      (∑ i ∈ s, star (z i) * v i) * star (∑ i ∈ s, star (z i) * v i) := by
    rw [show star (∑ i ∈ s, star (z i) * v i) = ∑ i ∈ s, star (v i) * z i by
      simp only [star_sum,star_mul,star_star], Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold rankOne
    ring
  rw [hg, Complex.star_def, Complex.mul_conj]
  exact ⟨Complex.ofReal_im _, Complex.normSq_nonneg _⟩


end GaussRepeaterNoGo.SymplecticCorrection

open MeasureTheory
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn (coherentVector husimiQ)
open scoped ENNReal

namespace GaussRepeaterNoGo.SymplecticCorrection

private theorem pureDensityOfUnit {J : Type} (u : Hilbert J) (hu : ‖u‖ = 1) : IsDensity (rankOne u) := by
  have hsum : HasSum (fun j => ‖u j‖ ^ (2 : ℝ≥0∞).toReal) 1 := by
    have h := ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.property).hasSum
    rw [← lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u, hu, Real.one_rpow] at h
    exact h
  have htr (j : J) : (rankOne u j j).re = ‖u j‖ ^ (2 : ℝ≥0∞).toReal := by
    unfold rankOne
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ENNReal.toReal_ofNat, Real.rpow_two, Complex.sq_norm]
  have he := hsum.congr_fun htr
  exact ⟨pureTraceClass u, purePositive u, he.summable, he.tsum_eq⟩

private theorem husimi_rankOne_is_sq_overlap {n : ℕ} (u : Hilbert (Occupation (Fin n))) (β : Fin n ⊕ Fin n → ℝ) :
    husimiQ (rankOne u) β = (2 * Real.pi) ^ (-(n : ℝ)) *
      ‖∑' j, star (u j) * coherentVector β j‖^2 := by
  let f j := star (u j) * coherentVector β j
  have hterm (i j : Occupation (Fin n)) : star (coherentVector β i) * rankOne u i j * coherentVector β j = star (f i) * f j := by
    simp only [f, rankOne, star_mul, star_star]
    ring
  unfold husimiQ
  simp_rw [hterm,tsum_mul_left,tsum_mul_right,← tsum_star]
  rw [mul_comm (star _), Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- Coherent vectors are total as soon as the Husimi law of every density has mass one. -/
theorem dense_coherent_family {n : ℕ} (c : (Fin n ⊕ Fin n → ℝ) → Hilbert (Occupation (Fin n)))
    (hc : ∀ β j, c β j = coherentVector β j)
    (hMass : ∀ ρ : State (Occupation (Fin n)), (∫ β, husimiQ ρ.coefficients β) = 1) :
    Dense (Submodule.span ℂ (Set.range c) : Set (Hilbert (Occupation (Fin n)))) := by
  classical
  let K := (Submodule.span ℂ (Set.range c)).topologicalClosure
  have hK : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    rw [Submodule.mem_bot]
    by_contra hn
    let u' := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hn' : 0 < ‖u‖ := norm_pos_iff.mpr hn
    have hu' : ‖u'‖ = 1 := by
      unfold u'
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn'.ne']
    have huK : u' ∈ Kᗮ := Submodule.smul_mem _ _ hu
    let ρ : State (Occupation (Fin n)) := ⟨rankOne u', pureDensityOfUnit u' hu'⟩
    have hzero (β : Fin n ⊕ Fin n → ℝ) : husimiQ ρ.coefficients β = 0 := by
      have hcK : c β ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨β,rfl⟩)
      have he : inner ℂ u' (c β) = 0 := Submodule.inner_left_of_mem_orthogonal hcK huK
      have he' : (∑' j, star (u' j) * coherentVector β j) = 0 := by
        rw [lp.inner_eq_tsum] at he
        calc
          _ = _ := tsum_congr fun j => by
            rw [RCLike.inner_apply]
            change _ = c β j * star (u' j)
            rw [hc,mul_comm]
          _ = 0 := he
      change husimiQ (rankOne u') β = 0
      rw [husimi_rankOne_is_sq_overlap,he',norm_zero,zero_pow (by decide),mul_zero]
    have h := hMass ρ
    simp [hzero] at h
  have hKT : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hK
  rw [dense_iff_closure_eq]
  change (K : Set (Hilbert (Occupation (Fin n)))) = _
  rw [hKT]
  rfl

end GaussRepeaterNoGo.SymplecticCorrection

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open MeasureTheory
open BosonicLearn (coherentVector husimiQ)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.SymplecticCorrection

private noncomputable def coherentAmplitude {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) (i : Fin n) : ℂ :=
    ((β (Sum.inl i) : ℂ) + Complex.I * (β (Sum.inr i) : ℂ)) / (Real.sqrt 2 : ℂ)

private theorem displacement_vacuum (a : ℂ) (m : ℕ) :
    displacementMatrix a m 0 = (Real.exp (-Complex.normSq a / 2) : ℂ) * a^m / (Real.sqrt (m.factorial : ℝ) : ℂ) := by
  have hfR : 0 < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast hfR.ne'
  have hs : (Real.sqrt (m.factorial : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hfR).ne'
  unfold displacementMatrix
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Nat.min_zero, zero_add, Finset.sum_range_one,
    Nat.sub_zero, pow_zero, Complex.ofReal_mul]
  field_simp
  have hR : (Real.sqrt (m.factorial : ℝ) : ℂ)^2 = (m.factorial : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hfR.le,Complex.ofReal_natCast]
  rw [hR]
  exact mul_comm _ _

private theorem coherent_displacement_vacuum {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) (u : Occupation (Fin n)) :
    productDisplacement (coherentAmplitude β) u 0 = coherentVector β u := by
  unfold productDisplacement coherentVector
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.zero_apply, displacement_vacuum, coherentAmplitude]
  have hnorm (x y : ℝ) :
      Complex.normSq (((x : ℂ) + Complex.I * (y : ℂ)) / (Real.sqrt 2 : ℂ)) = (x^2+y^2)/2 := by
    rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    unfold Complex.normSq
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [hnorm, div_pow]
  have he : -((β (Sum.inl i)^2 + β (Sum.inr i)^2) / 2) / 2 =
      -(β (Sum.inl i)^2 + β (Sum.inr i)^2) / 4 := by ring
  rw [he]
  ring

/-- The vacuum is cyclic for the Fock-space Weyl action, from the coherent-state resolution. -/
theorem vacuum_cyclic_for_fock_action {n : ℕ}
    (W : (Fin n → ℂ) → Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)))
    (hW : ∀ a x u, HasSum (fun v => productDisplacement a u v * x v) (W a x u))
    (hMass : ∀ ρ : State (Occupation (Fin n)), (∫ β, husimiQ ρ.coefficients β) = 1) :
    Dense (Submodule.span ℂ (Set.range fun a => W a (numberBasis (Occupation (Fin n)) 0)) : Set (Hilbert (Occupation (Fin n)))) := by
  let c (β : Fin n ⊕ Fin n → ℝ) := W (coherentAmplitude β) (numberBasis (Occupation (Fin n)) 0)
  have hc (β : Fin n ⊕ Fin n → ℝ) (u : Occupation (Fin n)) : c β u = coherentVector β u := by
    rw [show c β u = _ from matrix_action_on_number _ (W (coherentAmplitude β)) (hW (coherentAmplitude β)) u 0]
    exact coherent_displacement_vacuum β u
  apply (dense_coherent_family c hc hMass).mono
  exact Submodule.span_mono (fun v ⟨β,hβ⟩ => ⟨coherentAmplitude β,hβ⟩)

private theorem characteristic_zero {I : Type} [Fintype I] (M : QAlgorithms.Papers.Independent.Support50.P14.OscillatorKernel I)
    (hZ : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0) :
    oscillatorCharacteristic M 0 = ∑' u, M u u := by
  classical
  have hW (u v : Occupation I) : oscillatorWeylKernel 0 v u = (if v = u then 1 else 0) := by
    simp only [oscillatorWeylKernel, Pi.zero_apply, Complex.ofReal_zero, neg_zero, mul_zero, add_zero, zero_div, hZ]
    by_cases huv : v = u
    · subst v
      simp
    · obtain ⟨i,hi⟩ : ∃ i, v i ≠ u i := by simpa [funext_iff] using huv
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).trans (if_neg huv).symm
  unfold oscillatorCharacteristic
  apply tsum_congr
  intro u
  simp_rw [hW]
  rw [tsum_eq_single u]
  · simp
  · intro v hv
    simp [hv]


/-- The established Husimi Fourier formula normalizes the coherent-state law at the zero probe. -/
theorem husimi_mass_of_fourier {n : ℕ} (ρ : State (Occupation (Fin n)))
    (hZero : ∀ m n, displacementMatrix 0 m n = if m = n then 1 else 0)
    (hFourier : ∀ t : Fin n ⊕ Fin n → ℝ,
      (∫ β : Fin n ⊕ Fin n → ℝ, Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) *
        (husimiQ ρ.coefficients β : ℂ)) = (Real.exp (-(∑ j, t j ^ 2) / 4) : ℂ) *
        oscillatorCharacteristic ρ.coefficients
          (fun a : Fin n × Fin 2 => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)))
    (hInt : Integrable (husimiQ ρ.coefficients)) : (∫ β, husimiQ ρ.coefficients β) = 1 := by
  have hdiag (u : Occupation (Fin n)) : ρ.coefficients u u = ((ρ.coefficients u u).re : ℂ) := by
    have hz := (ρ.density.2.1 {u} (fun _ => 1)).1
    simp at hz
    apply Complex.ext <;> simp [hz]
  have ht : (∑' u, ρ.coefficients u u) = 1 := by
    rw [tsum_congr hdiag]
    change (∑' u, Complex.ofRealCLM ((ρ.coefficients u u).re)) = _
    rw [← Complex.ofRealCLM.map_tsum ρ.density.2.2.1, ρ.density.2.2.2]
    simp
  have hprobe : (fun a : Fin n × Fin 2 => if a.2 = 0 then (0 : Fin n ⊕ Fin n → ℝ) (Sum.inl a.1)
      else (0 : Fin n ⊕ Fin n → ℝ) (Sum.inr a.1)) = 0 := by ext; simp
  have h := hFourier 0
  rw [hprobe, characteristic_zero _ hZero, ht] at h
  simp at h
  have h' := Complex.ofRealCLM.integral_comp_comm hInt
  change (∫ β, (husimiQ ρ.coefficients β : ℂ)) = ((∫ β, husimiQ ρ.coefficients β : ℝ) : ℂ) at h'
  exact_mod_cast h'.symm.trans h

end GaussRepeaterNoGo.SymplecticCorrection

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion rankOne State)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.SymplecticCorrection

abbrev GroupPhase (n : ℕ) := Fin n ⊕ Fin n

noncomputable def groupAmp {n : ℕ} (t : GroupPhase n → ℝ) (j : Fin n) : ℂ :=
    (-(t (Sum.inr j) : ℂ) + Complex.I * (t (Sum.inl j) : ℂ)) / (Real.sqrt 2 : ℂ)

private theorem groupAmp_add {n : ℕ} (x y : GroupPhase n → ℝ) : groupAmp (x+y) = groupAmp x + groupAmp y := by
  funext j
  simp only [groupAmp,Pi.add_apply]
  push_cast
  ring

private theorem groupAmp_neg {n : ℕ} (x : GroupPhase n → ℝ) : groupAmp (-x) = -groupAmp x := by
  funext j
  simp only [groupAmp,Pi.neg_apply]
  push_cast
  ring

private theorem groupAmp_zero {n : ℕ} : groupAmp (0 : GroupPhase n → ℝ) = 0 := by
  funext j
  simp [groupAmp]

private theorem groupAmp_surjective (n : ℕ) : Function.Surjective (groupAmp (n := n)) := by
  intro a
  refine ⟨Sum.elim (fun i => Real.sqrt 2 * (a i).im) (fun i => -(Real.sqrt 2 * (a i).re)), ?_⟩
  funext j
  unfold groupAmp
  simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_neg,Complex.ofReal_mul,neg_neg]
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  apply (div_eq_iff h2).2
  calc
    _ = ((a j).re + Complex.I * (a j).im) * (Real.sqrt 2 : ℂ) := by ring
    _ = _ := by rw [mul_comm Complex.I, Complex.re_add_im]

noncomputable def groupOmega (n : ℕ) : Matrix (GroupPhase n) (GroupPhase n) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0

private theorem groupOmega_mulVec {n : ℕ} (y : GroupPhase n → ℝ) :
    groupOmega n *ᵥ y = Sum.elim (fun i => y (Sum.inr i)) (fun i => -y (Sum.inl i)) := by
  funext i
  cases i with
  | inl i => simp [groupOmega,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,Matrix.zero_apply]
  | inr i => simp [groupOmega,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,Matrix.zero_apply]

private theorem groupPhase_formula {n : ℕ} (x y : GroupPhase n → ℝ) :
    displacementPhase (groupAmp x) (groupAmp y) =
      Complex.exp (-(Complex.I / 2) * ((x ⬝ᵥ (groupOmega n *ᵥ y) : ℝ) : ℂ)) := by
  unfold displacementPhase
  rw [← Complex.exp_sum]
  congr 1
  have hphase (j : Fin n) : (groupAmp x j * star (groupAmp y j) - star (groupAmp x j) * groupAmp y j) / 2 =
      -(Complex.I / 2) * (((x (Sum.inl j)*y (Sum.inr j) - x (Sum.inr j)*y (Sum.inl j)) : ℝ) : ℂ) := by
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
    have h2 : (Real.sqrt 2 : ℂ)^2 = 2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
    simp only [groupAmp, Complex.star_def,map_div₀,map_add,map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    field_simp
    rw [h2]
    ring
  simp_rw [hphase, ← Finset.mul_sum, ← Complex.ofReal_sum]
  congr 2
  rw [groupOmega_mulVec]
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib,sub_eq_add_neg]

private theorem grouped_symplectic_preserves_phase {n : ℕ} (T : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (hT : T.transpose * groupOmega n * T = groupOmega n) (x y : GroupPhase n → ℝ) :
    displacementPhase (groupAmp (T *ᵥ x)) (groupAmp (T *ᵥ y)) = displacementPhase (groupAmp x) (groupAmp y) := by
  rw [groupPhase_formula, groupPhase_formula]
  congr 2
  have h : (T *ᵥ x) ⬝ᵥ (groupOmega n *ᵥ (T *ᵥ y)) = x ⬝ᵥ (groupOmega n *ᵥ y) := by
    rw [← Matrix.vecMul_transpose T x, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hT]
  exact_mod_cast h

def groupedProbe {n : ℕ} (t : GroupPhase n → ℝ) : Fin n × Fin 2 → ℝ :=
  fun a => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)

private theorem grouped_productDisplacement {n : ℕ} (t : GroupPhase n → ℝ) :
    productDisplacement (groupAmp t) = oscillatorWeylKernel (groupedProbe t) := by
  funext u v
  unfold productDisplacement oscillatorWeylKernel
  apply Finset.prod_congr rfl
  intro j _
  simp [groupAmp,groupedProbe]

private theorem displacementPhase_opposite {n : ℕ} (a : Fin n → ℂ) : displacementPhase a (-a) = 1 := by
  unfold displacementPhase
  apply Finset.prod_eq_one
  intro j _
  have h : (a j * star (-a j) - star (a j) * -a j) / 2 = 0 := by rw [star_neg]; ring
  rw [Pi.neg_apply,h,Complex.exp_zero]

/-- A Gaussian pure state with inverse-pullback vacuum covariance supplies a Fock-space
isometry implementing the corresponding real symplectic map on Weyl operators. -/
theorem symplectic_weyl_isometry_of_pure_covariance {n : ℕ}
    (W : (Fin n → ℂ) → Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)))
    (hAction : ∀ a x u, HasSum (fun v => productDisplacement a u v * x v) (W a x u))
    (h0 : W 0 = LinearIsometry.id)
    (hW : ∀ a b x, W a (W b x) = displacementPhase a b • W (a+b) x)
    (hStar : ∀ (a : Fin n → ℂ) i j, star (productDisplacement (-a) i j) = productDisplacement a j i)
    (hPairing : ∀ (a : Fin n → ℂ) (X : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) (R : NuclearExpansion X),
      (∑' i, ∑' j, productDisplacement a i j * X j i) = ∑' k, inner ℂ (R.right k) (W a (R.left k)))
    (hMass : ∀ ρ : State (Occupation (Fin n)), (∫ β, BosonicLearn.husimiQ ρ.coefficients β) = 1)
    (T : Matrix (GroupPhase n) (GroupPhase n) ℝ) (hT : T.transpose * groupOmega n * T = groupOmega n)
    (ψ : Hilbert (Occupation (Fin n)))
    (hψ : ∀ t : GroupPhase n → ℝ,
      oscillatorCharacteristic (rankOne ψ) (groupedProbe (T *ᵥ t)) =
        Complex.exp (((-(∑ i, t i ^ 2)/4 : ℝ)) : ℂ)) :
    ∃ U : Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)),
      U (numberBasis (Occupation (Fin n)) 0) = ψ ∧
        ∀ (t : GroupPhase n → ℝ) x, U (W (groupAmp t) x) = W (groupAmp (T *ᵥ t)) (U x) := by
  let v := numberBasis (Occupation (Fin n)) 0
  let f (t : GroupPhase n → ℝ) := W (groupAmp t) v
  let g (t : GroupPhase n → ℝ) := W (groupAmp (T *ᵥ t)) ψ
  have hd : Dense (Submodule.span ℂ (Set.range f) : Set (Hilbert (Occupation (Fin n)))) := by
    apply (vacuum_cyclic_for_fock_action W hAction hMass).mono
    apply Submodule.span_mono
    rintro _ ⟨a,rfl⟩
    obtain ⟨t,rfl⟩ := groupAmp_surjective n a
    exact ⟨t,rfl⟩
  have hVac (t : GroupPhase n → ℝ) : inner ℂ v (f t) = Complex.exp (((-(∑ i, t i ^ 2)/4 : ℝ)) : ℂ) := by
    have hj : inner ℂ v (f t) = f t 0 := by
      change inner ℂ ((numberBasis (Occupation (Fin n))) 0) (f t) = _
      rw [← (numberBasis (Occupation (Fin n))).repr_symm_single 0]
      change inner ℂ (lp.single (E := fun _ : Occupation (Fin n) => ℂ) 2 (0 : Occupation (Fin n)) (1 : ℂ)) (f t) = _
      simp [lp.inner_single_left,RCLike.inner_apply]
    rw [hj, show f t 0 = _ from matrix_action_on_number _ (W (groupAmp t)) (hAction (groupAmp t)) 0 0]
    unfold productDisplacement
    have hnorm (j : Fin n) : Complex.normSq (groupAmp t j) = (t (Sum.inl j)^2+t (Sum.inr j)^2)/2 := by
      unfold groupAmp
      rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
      unfold Complex.normSq
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      ring
    have hv (j : Fin n) : displacementMatrix (groupAmp t j) 0 0 =
        Real.exp (-(t (Sum.inl j)^2+t (Sum.inr j)^2)/4) := by
      simp [displacementMatrix, hnorm]
      ring_nf
    simp only [Pi.zero_apply,hv,← Complex.ofReal_prod,← Real.exp_sum,← Complex.ofReal_exp]
    congr 2
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hAux (a : Fin n → ℂ) (x : Hilbert (Occupation (Fin n))) : W a (W (-a) x) = x := by
    rw [hW, displacementPhase_opposite, add_neg_cancel,h0,one_smul]
    rfl
  have hψ' (t : GroupPhase n → ℝ) : inner ℂ ψ (g t) = inner ℂ v (f t) := by
    rw [hVac]
    rw [← rankOne_weyl_expectation productDisplacement W hStar hAux hPairing (groupAmp (T *ᵥ t)) ψ]
    simp only [grouped_productDisplacement]
    exact hψ t
  have hGram (a b : Fin n → ℂ) (x : Hilbert (Occupation (Fin n))) :
      inner ℂ (W a x) (W b x) = displacementPhase (-a) b * inner ℂ x (W (-a+b) x) := by
    have he : W (-a) (W a x) = x := by simpa only [neg_neg] using hAux (-a) x
    rw [← (W (-a)).inner_map_map (W a x) (W b x), he, hW, inner_smul_right]
  have hgEq (t u : GroupPhase n → ℝ) : inner ℂ (f t) (f u) = inner ℂ (g t) (g u) := by
    change inner ℂ (W (groupAmp t) v) (W (groupAmp u) v) = inner ℂ (W (groupAmp (T *ᵥ t)) ψ) (W (groupAmp (T *ᵥ u)) ψ)
    rw [hGram,hGram, ← groupAmp_neg, ← groupAmp_neg, ← groupAmp_add, ← groupAmp_add, ← Matrix.mulVec_neg,
      ← Matrix.mulVec_add, grouped_symplectic_preserves_phase T hT]
    rw [hψ' (-t+u)]
  obtain ⟨U,hU,hI⟩ := isometric_intertwiner_of_dense_gram f g hd hgEq
    (fun a => (W (groupAmp a)).toContinuousLinearMap) (fun a => (W (groupAmp (T *ᵥ a))).toContinuousLinearMap)
    (· + ·) (fun a b => displacementPhase (groupAmp a) (groupAmp b))
    (fun a b => by simpa [f, groupAmp_add] using hW (groupAmp a) (groupAmp b) v)
    (fun a b => by simpa [g, Matrix.mulVec_add, groupAmp_add, grouped_symplectic_preserves_phase T hT] using hW (groupAmp (T *ᵥ a)) (groupAmp (T *ᵥ b)) ψ)
  refine ⟨U,?_,hI⟩
  simpa [f,g, Matrix.mulVec_zero, groupAmp_zero,h0] using hU 0

private theorem groupOmega_square (n : ℕ) : groupOmega n * groupOmega n = -1 := by
  unfold groupOmega
  rw [Matrix.fromBlocks_multiply]
  ext a b
  cases a <;> cases b <;> simp [Matrix.one_apply]

private theorem grouped_inverse_pure_form {n : ℕ} (T : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (hT : T.transpose * groupOmega n * T = groupOmega n) :
    ∃ R : Matrix (GroupPhase n) (GroupPhase n) ℝ,
      R * T = 1 ∧ ((1/2 : ℝ) • (R.transpose * R)).PosDef ∧
        ((1/2 : ℝ) • (R.transpose * R)) * groupOmega n * ((1/2 : ℝ) • (R.transpose * R)) = (1/4 : ℝ) • groupOmega n := by
  let Ω := groupOmega n
  let R := -(Ω * T.transpose * Ω)
  have hΩ : Ω * Ω = -1 := groupOmega_square n
  have hRT : R*T = 1 := by
    calc
      _ = -(Ω * (T.transpose * Ω * T)) := by unfold R; noncomm_ring
      _ = _ := by rw [hT,hΩ,neg_neg]
  have hTR : T*R = 1 := mul_eq_one_comm.mp hRT
  have hRTt : T.transpose * R.transpose = 1 := by rw [← Matrix.transpose_mul,hRT,Matrix.transpose_one]
  have hR : R.transpose * Ω * R = Ω := by
    calc
      _ = R.transpose * (T.transpose * Ω * T) * R := by rw [hT]
      _ = (T*R).transpose * Ω * (T*R) := by rw [Matrix.transpose_mul]; noncomm_ring
      _ = _ := by simp [hTR]
  have hR' : R * Ω * R.transpose = Ω := by
    calc
      _ = -(Ω * T.transpose * (Ω * Ω) * R.transpose) := by unfold R; noncomm_ring
      _ = Ω * (T.transpose * R.transpose) := by rw [hΩ]; noncomm_ring
      _ = _ := by simp [hRTt]
  have hrInj : Function.Injective R.mulVec := by
    intro x y h
    have e := congrArg (fun z => T *ᵥ z) h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hTR, Matrix.one_mulVec, Matrix.one_mulVec] at e
  have hi : ((1/2 : ℝ) • (1 : Matrix (GroupPhase n) (GroupPhase n) ℝ)).PosDef := by
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal fun _ => by norm_num
  refine ⟨R,hRT,?_,?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using
      hi.conjTranspose_mul_mul_same hrInj
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hp : R.transpose * R * Ω * (R.transpose * R) = Ω := by
      calc
        _ = R.transpose * (R * Ω * R.transpose) * R := by noncomm_ring
        _ = _ := by rw [hR',hR]
    rw [hp]
    norm_num [Ω]

/-- Centered pure covariance realization suffices for all real symplectic transformations. -/
theorem pure_covariance_implies_symplectic_weyl_action {n : ℕ}
    (W : (Fin n → ℂ) → Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)))
    (hAction : ∀ a x u, HasSum (fun v => productDisplacement a u v * x v) (W a x u))
    (h0 : W 0 = LinearIsometry.id)
    (hW : ∀ a b x, W a (W b x) = displacementPhase a b • W (a+b) x)
    (hStar : ∀ (a : Fin n → ℂ) i j, star (productDisplacement (-a) i j) = productDisplacement a j i)
    (hPairing : ∀ (a : Fin n → ℂ) (X : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) (R : NuclearExpansion X),
      (∑' i, ∑' j, productDisplacement a i j * X j i) = ∑' k, inner ℂ (R.right k) (W a (R.left k)))
    (hMass : ∀ ρ : State (Occupation (Fin n)), (∫ β, BosonicLearn.husimiQ ρ.coefficients β) = 1)
    (hPure : ∀ V : Matrix (GroupPhase n) (GroupPhase n) ℝ, V.PosDef →
      V * groupOmega n * V = (1/4 : ℝ) • groupOmega n →
      ∃ ψ : Hilbert (Occupation (Fin n)), ∀ t : GroupPhase n → ℝ,
        oscillatorCharacteristic (rankOne ψ) (groupedProbe t) = Complex.exp ((-(t ⬝ᵥ (V *ᵥ t))/2 : ℝ) : ℂ))
    (T : Matrix (GroupPhase n) (GroupPhase n) ℝ) (hT : T.transpose * groupOmega n * T = groupOmega n) :
    ∃ U : Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)),
        ∀ (t : GroupPhase n → ℝ) x, U (W (groupAmp t) x) = W (groupAmp (T *ᵥ t)) (U x) := by
  obtain ⟨R,hRT,hpos,hform⟩ := grouped_inverse_pure_form T hT
  obtain ⟨ψ,hψ⟩ := hPure _ hpos hform
  have hVac (t : GroupPhase n → ℝ) : oscillatorCharacteristic (rankOne ψ) (groupedProbe (T *ᵥ t)) =
      Complex.exp (((-(∑ i, t i ^ 2)/4 : ℝ)) : ℂ) := by
    rw [hψ]
    congr 2
    have e : R *ᵥ (T *ᵥ t) = t := by rw [Matrix.mulVec_mulVec,hRT,Matrix.one_mulVec]
    have hh (x : GroupPhase n → ℝ) : x ⬝ᵥ ((R.transpose * R) *ᵥ x) = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    rw [Matrix.smul_mulVec,dotProduct_smul,hh,e]
    simp only [smul_eq_mul,dotProduct,pow_two]
    ring
  obtain ⟨U,_,hU⟩ := symplectic_weyl_isometry_of_pure_covariance W hAction h0 hW hStar hPairing hMass T hT ψ hVac
  exact ⟨U,hU⟩

end GaussRepeaterNoGo.SymplecticCorrection

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo.SymplecticCorrection

private def toGrouped {n : ℕ} : (Fin n × Fin 2) ≃ GroupPhase n where
  toFun := fun a => if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := fun ⟨i,j⟩ => by fin_cases j <;> rfl
  right_inv := fun a => by cases a <;> rfl

private theorem grouped_variance {n : ℕ} (V : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (t : GroupPhase n → ℝ) :
    (∑ a : Fin n × Fin 2, ∑ b : Fin n × Fin 2, t (toGrouped a) * (2 * V (toGrouped a) (toGrouped b)) * t (toGrouped b)) =
      2 * (t ⬝ᵥ (V *ᵥ t)) := by
  calc
    _ = ∑ a : GroupPhase n, ∑ b : GroupPhase n, t a * (2 * V a b) * t b := by
      trans ∑ a : Fin n × Fin 2, ∑ b : GroupPhase n, t (toGrouped a) * (2 * V (toGrouped a) b) * t b
      · exact Finset.sum_congr rfl fun a _ => toGrouped.sum_comp (fun b => t (toGrouped a) * (2 * V (toGrouped a) b) * t b)
      · exact toGrouped.sum_comp (fun a => ∑ b : GroupPhase n, t a * (2 * V a b) * t b)
    _ = _ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The published centered Gaussian characteristic in interleaved coordinates gives
its grouped half-anticommutator quadratic form. -/
theorem grouped_pure_characteristic {n : ℕ} (V : Matrix (GroupPhase n) (GroupPhase n) ℝ)
    (ψ : Hilbert (Occupation (Fin n)))
    (h : ∀ ξ : Fin n × Fin 2 → ℝ,
      oscillatorCharacteristic (rankOne ψ) ξ = Complex.exp
        ((-(∑ a, ∑ b, ξ a * (2 * V (toGrouped a) (toGrouped b)) * ξ b) / 4 : ℝ) : ℂ)) :
    ∀ t : GroupPhase n → ℝ,
      oscillatorCharacteristic (rankOne ψ)
        (fun a : Fin n × Fin 2 => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)) =
        Complex.exp ((-(t ⬝ᵥ (V *ᵥ t))/2 : ℝ) : ℂ) := by
  intro t
  rw [show (fun a : Fin n × Fin 2 => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)) =
      (fun a => t (toGrouped a)) from by funext a; by_cases ha : a.2 = 0 <;> simp [toGrouped,ha]]
  rw [h,grouped_variance]
  congr 2
  ring

end GaussRepeaterNoGo.SymplecticCorrection

namespace GaussRepeaterNoGo.SymplecticCorrection

theorem _root_.solution (n : ℕ) :
    ∃ W : (Fin n → ℂ) → Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)),
      (∀ (a : Fin n → ℂ) (x : Hilbert (Occupation (Fin n))) (u : Occupation (Fin n)),
        HasSum (fun v : Occupation (Fin n) => (∏ i, displacementMatrix (a i) (u i) (v i)) * x v) (W a x u)) ∧
      ∀ (T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        let Ω := Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
        T.transpose * Ω * T = Ω →
        ∃ U : Hilbert (Occupation (Fin n)) →ₗᵢ[ℂ] Hilbert (Occupation (Fin n)),
          ∀ (t : Fin n ⊕ Fin n → ℝ) x,
            let a (s : Fin n ⊕ Fin n → ℝ) (i : Fin n) : ℂ :=
              (-(s (Sum.inr i) : ℂ) + Complex.I * (s (Sum.inl i) : ℂ)) / (Real.sqrt 2 : ℂ)
            U (W (a t) x) = W (a (T *ᵥ t)) (U x) := by
  obtain ⟨W,hAction,h0,hMul⟩ := GaussRepeaterNoGo.fock_weyl_operator_action (I := Fin n)
  refine ⟨W,hAction,?_⟩
  intro T Ω hT
  apply pure_covariance_implies_symplectic_weyl_action W hAction h0 hMul ?_ ?_ ?_ ?_ T hT
  · intro a u v
    unfold productDisplacement
    rw [star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, (BosonicLearn.displacementMatrix_unitary (a i) (u i) (v i)).1, star_star]
  · intro a X R
    exact (BosonicLearn.effect_trace_pairing _ (W a).toContinuousLinearMap (hAction a) X R).2.2.2
  · intro ρ
    have h := BosonicLearn.husimi_fourier ρ
    exact husimi_mass_of_fourier ρ (fun i j => (BosonicLearn.displacementMatrix_unitary 0 i j).2.1)
      h.2.2.2.2 h.2.2.2.1
  · intro V hV hPV
    obtain ⟨ρ,hρ,ψ,_,hψ⟩ := BosonicResources.pure_covariance_realization V hV hPV
    refine ⟨ψ,grouped_pure_characteristic V ψ ?_⟩
    intro ξ
    change QAlgorithms.Papers.Independent.Support50.P14.GaussianAt ρ.coefficients
      (fun _ => 0) (fun a b => 2 * V (toGrouped a) (toGrouped b)) at hρ
    have h := hρ.2 ξ
    rw [hψ] at h
    simpa [QAlgorithms.Papers.Independent.Support50.P14.varianceForm,
      QAlgorithms.Papers.Independent.Support50.P14.meanForm] using h

end GaussRepeaterNoGo.SymplecticCorrection
