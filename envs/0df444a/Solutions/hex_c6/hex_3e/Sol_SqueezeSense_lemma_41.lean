-- Prove2me | solution 1 for SqueezeSense.lemma_41
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:28:40.76924+00:00
-- url     : https://prove2.me/submissions/f483b475-d400-4c09-8586-4ff2b2bb6702

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

namespace SqueezeSense
open MeasureTheory ProbabilityTheory

def L31 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0), uInt (fun ys => ENNReal.ofReal (localF (pParityUnit (vz z) U) ys)) ≤
      ENNReal.ofReal (Real.exp (-(1 / 12) * Real.exp (-5 * z ^ 2 / 2)))

def L41 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0) (σ : Fin 1 → Bool), uInt (fun ys => ENNReal.ofReal |walsh (pHTUnit (vz z) U) σ ys|) ≤
      ENNReal.ofReal (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2) * hw σ))

end SqueezeSense

-- HTWeighted
section
namespace SqueezeSense

/-- The two local Walsh modes at a unit node, integrated together. This
form avoids a subadditivity assumption for lower integrals over adaptive paths. -/
def HTWeightedUnit : Prop :=
  ∀ (z : ℝ), 1 ≤ z → ∀ U : UTree, U.Valid 1 1 0 →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      uInt (fun ys => ENNReal.ofReal
        (a * |walsh (pHTUnit (vz z) U) (fun _ => false) ys| +
         b * |walsh (pHTUnit (vz z) U) (fun _ => true) ys|)) ≤
        ENNReal.ofReal (a + b * Real.exp (-gammaZ z))

end SqueezeSense
end

-- WalshLocal
section
namespace SqueezeSense

variable {t : ℕ}

theorem walshSign_product (x s : Fin t → Bool) :
    walshSign x s = ∏ i, if s i then sgn (x i) else 1 := by
  have he (i : Fin t) : (if s i then sgn (x i) else 1) = (if x i && s i then (-1 : ℝ) else 1) := by
    cases s i <;> simp [sgn]
  simp_rw [he]
  rw [← Finset.prod_filter, Finset.prod_const]
  change walshSign x s = (-1 : ℝ) ^ dotNat x s
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (dotNat x s) with h | h <;> simp [walshSign, dotOdd, h]

theorem walsh_cancel (s : Fin t → Bool) (hs : s ≠ zeroStr t) :
    ∑ x, walshSign x s = 0 := by
  simp_rw [walshSign_product]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool) (fun i x => if s i then sgn x else 1)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases h : s i <;> simp [h, sgn, zeroStr] at hi ⊢

theorem walsh_zero (x : Fin t → Bool) : walshSign x (zeroStr t) = 1 := by
  simp [walshSign_product, zeroStr]

theorem parity_weighted_sum (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) (b : Bool) :
    (∑ x ∈ Finset.univ.filter (fun x => dotOdd x s = b), f x) =
      ((∑ x, f x) + sgn b * (∑ x, walshSign x s * f x)) / 2 := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases b <;> cases h : dotOdd x s <;> simp [sgn, walshSign, h]

theorem parity_card_real (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    ((Finset.univ.filter (fun x => dotOdd x s = b)).card : ℝ) = 2 ^ t / 2 := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, walsh_cancel s hs, mul_zero,
    add_zero] using parity_weighted_sum (fun _ => 1) s b

theorem avgParityClass_eq {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    avgParityClass p s b y = avgAll (fun x => p x y) + sgn b * walsh p s y := by
  rw [avgParityClass, parity_card_real s hs b, parity_weighted_sum (fun x => p x y), walsh, avgAll, avgAll]
  ring

theorem sum_nonzero_walsh (g : (Fin t → Bool) → ℝ) :
    (∑ s, g s) = g (zeroStr t) + ∑ s ∈ nonzeroStrs t, g s := by
  classical
  have he : nonzeroStrs t = Finset.univ.erase (zeroStr t) := by ext; simp [nonzeroStrs]
  rw [he]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

theorem localF_eq_avgWalsh {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) :
    localF p y = avgAll (fun s => |walsh p s y|) := by
  have h0 : |walsh p (zeroStr t) y| = avgAll (fun x => p x y) := by
    simp only [walsh, walsh_zero, one_mul]
    exact abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hn i) (by positivity))
  have he (s : Fin t → Bool) (hs : s ∈ nonzeroStrs t) :
      1 / 2 * |avgParityClass p s true y - avgParityClass p s false y| = |walsh p s y| := by
    have hne := (Finset.mem_filter.mp hs).2
    rw [avgParityClass_eq p y s hne, avgParityClass_eq p y s hne]
    generalize walsh p s y = u
    generalize avgAll (fun x => p x y) = a
    rw [show a + sgn true * u - (a + sgn false * u) = (-2 : ℝ) * u by simp [sgn]; ring,
      abs_mul]
    norm_num
    ring
  have hsum := Finset.sum_congr (s₁ := nonzeroStrs t) rfl he
  unfold localF avgNonzeroR
  rw [hsum]
  conv_rhs => rw [avgAll, sum_nonzero_walsh, h0]
  by_cases ht : t = 0
  · subst t
    have hempty : nonzeroStrs 0 = ∅ := by
      ext s
      have he' : s = zeroStr 0 := funext fun i => Fin.elim0 i
      simp [nonzeroStrs, he']
    simp [hempty]
  · have hne : (2 : ℝ)^t - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) ht).ne'
    field_simp

end SqueezeSense
end

-- UnitOverlap
section
namespace SqueezeSense
open MeasureTheory

private lemma unit_gauss_product (z r s a b : ℝ) (y : E2) :
    g2 (vec2 (r*a) (r*b)) (vz z) y * g2 (vec2 (s*a) (s*b)) (vz z) y =
      Real.exp (-(5 / 2) * z ^ 2 * (r-s)^2 * (a^2+b^2)) *
        (g2 (vec2 (((r+s)/2)*a) (((r+s)/2)*b)) (vz z) y)^2 := by
  have hn (x : ℝ) : ‖y - vec2 (x*a) (x*b)‖ ^ 2 = (y 0 - x*a)^2 + (y 1 - x*b)^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vec2, Real.norm_eq_abs]
  have he (x : ℝ) : -(‖y - vec2 (x*a) (x*b)‖ ^ 2) / (2 * vz z) =
      -5 * z^2 * ((y 0 - x*a)^2 + (y 1 - x*b)^2) := by
    rw [hn, vz, div_eq_mul_inv, mul_inv, one_div, inv_inv]
    ring
  unfold g2
  simp only [he]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    mul_left_comm (Real.exp _), ← Real.exp_add, ← pow_two]
  congr 2
  ring

theorem unit_dens_nonneg (z : ℝ) (U : UTree) (m : ℝ) (ys : List E2) :
    0 ≤ U.dens (vz z) m ys := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens]
  | coin next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      exact mul_nonneg (by unfold coinDens; split <;> norm_num) (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (by unfold g2 vz; positivity) (ih y ys)

theorem unit_dens_continuous (v : ℝ) (U : UTree) (ys : List E2) :
    Continuous (fun m => U.dens v m ys) := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens, continuous_const]
  | coin next ih =>
    cases ys with
    | nil => exact continuous_const
    | cons y ys => exact continuous_const.mul (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => exact continuous_const
    | cons y ys =>
      have hm : Continuous (fun m : ℝ => vec2 (m*a) (m*b)) := by
        unfold vec2
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (f := fun m : ℝ => ![m*a,m*b]) ?_
        apply continuous_pi
        intro i
        fin_cases i <;> simp <;> fun_prop
      simp only [UTree.dens, g2]
      exact (continuous_const.mul
        ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)).mul (ih y ys)

/-- A transcript-wise overlap estimate, even for nonmeasurable policies.
Over a unit interval, the sum of squared observation lengths is at most one. -/
theorem unit_dens_pair (z r s M : ℝ) (hM : (r-s)^2 ≤ M) (U : UTree)
    (t : ℝ) (ht : 0 ≤ t) (hU : U.Valid 1 1 t) (ys : List E2) :
    Real.exp (-(5 / 2) * z^2 * M * (1-t)) * (U.dens (vz z) ((r+s)/2) ys)^2 ≤
      U.dens (vz z) r ys * U.dens (vz z) s ys := by
  induction U generalizing t ys with
  | leaf =>
    rw [UTree.Valid] at hU
    cases ys <;> simp [UTree.dens, hU]
  | coin next ih =>
    rw [UTree.Valid] at hU
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      simp only [UTree.dens, mul_pow]
      rw [mul_mul_mul_comm (coinDens y), ← pow_two, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih y t ht (hU y) ys) (sq_nonneg _)
  | exp d a b next ih =>
    rw [UTree.Valid] at hU
    obtain ⟨hd, htd, hab, _, hN⟩ := hU
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys =>
      have h₁ : a^2 + b^2 ≤ d := ((Real.sqrt_le_iff.mp hab).2).trans (by nlinarith)
      have h₂ := mul_le_mul hM h₁ (by positivity) ((sq_nonneg _).trans hM)
      have he :
          Real.exp (-(5/2) * z^2 * M * (1-t)) ≤
            Real.exp (-(5/2) * z^2 * (r-s)^2 * (a^2+b^2)) *
            Real.exp (-(5/2) * z^2 * M * (1-(t+d))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg z)]
      simp only [UTree.dens, mul_pow]
      rw [mul_mul_mul_comm (g2 _ _ _), unit_gauss_product]
      refine (mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left (ih y (t+d) (by linarith) (hN y) ys)
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

end SqueezeSense
end

-- NormGauss
section
open MeasureTheory

namespace SqueezeSense

theorem gauss_total (μ : E2) (v : ℝ) (hv : 0 < v) :
    intE2 (fun y => ENNReal.ofReal (g2 μ v y)) = 1 := by
  let b := (2 * v)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hn : ∫ y, g2 μ v y = 1 := by
    have h (y : E2) : -(‖y - μ‖ ^ 2) / (2 * v) = -b * ‖y - μ‖ ^ 2 := by
      unfold b
      ring
    simp only [g2, h]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : E2 => Real.exp (-b * ‖y‖ ^ 2)) μ,
      GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    norm_num [E2, finrank_euclideanSpace, b]
    field_simp
  have hi : Integrable (g2 μ v) volume := by
    by_contra h
    have h0 := integral_undef h
    rw [hn] at h0
    exact one_ne_zero h0
  have hp : 0 ≤ᵐ[volume] (g2 μ v) := by
    refine ae_of_all _ fun y => ?_
    change 0 ≤ g2 μ v y
    unfold g2
    positivity
  rw [intE2, ← ofReal_integral_eq_lintegral_ofReal hi hp, hn, ENNReal.ofReal_one]

theorem coin_total : intE2 (fun y => ENNReal.ofReal (coinDens y)) = 1 := by
  let S := Set.Icc (0 : Fin 2 → ℝ) 1
  have hs : MeasurableSet S := measurableSet_Icc
  let C := WithLp.ofLp (p := 2) ⁻¹' S
  have hc : MeasurableSet C := hs.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have h (y : E2) : ENNReal.ofReal (coinDens y) = C.indicator (fun _ => (1 : ENNReal)) y := by
    have he : y ∈ C ↔ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) := by
      change (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ 1) ↔ _
      simp only [Fin.forall_fin_two]
      tauto
    simp [Set.indicator, he, coinDens, apply_ite ENNReal.ofReal]
  simp only [intE2, h]
  rw [lintegral_indicator hc, setLIntegral_one]
  rw [show volume C = volume S from
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hs.nullMeasurableSet]
  simp [S, Real.volume_Icc_pi]

end SqueezeSense
end

-- TreeIntegral
section
namespace SqueezeSense
open MeasureTheory

/-- Properties of lower integration that hold even when branch choices
are not measurable. In particular the direction of additivity is essential. -/
structure Lower {X : Type} (I : (X → ENNReal) → ENNReal) : Prop where
  mono : ∀ {f g : X → ENNReal}, (∀ x, f x ≤ g x) → I f ≤ I g
  zero : I (fun _ => 0) = 0
  const_mul : ∀ (c : ENNReal) (f : X → ENNReal), c ≠ ⊤ → I (fun x => c * f x) = c * I f
  add_le : ∀ (f g : X → ENNReal), I f + I g ≤ I (fun x => f x + g x)

variable {X Y : Type} {I : (X → ENNReal) → ENNReal} {J : (Y → ENNReal) → ENNReal}

namespace Lower

theorem mul_const (h : Lower I) (c : ENNReal) (f : X → ENNReal) (hc : c ≠ ⊤) :
    I (fun x => f x * c) = I f * c := by
  simpa only [mul_comm c] using h.const_mul c f hc

theorem sum_le (h : Lower I) {ι : Type*} (s : Finset ι) (f : ι → X → ENNReal) :
    (∑ i ∈ s, I (f i)) ≤ I (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, h.zero, le_refl]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (h.add_le (f i) (fun x => ∑ j ∈ s, f j x))

theorem tsum_le (h : Lower I) {ι : Type*} (f : ι → X → ENNReal) :
    (∑' i, I (f i)) ≤ I (fun x => ∑' i, f i x) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => (h.sum_le s f).trans (h.mono fun _ => ENNReal.sum_le_tsum s)

theorem intSum (h : Lower I) (h' : Lower J) : Lower (SqueezeSense.intSum I J) where
  mono := fun hfg => add_le_add (h.mono fun x => hfg (.inl x)) (h'.mono fun y => hfg (.inr y))
  zero := by simp only [SqueezeSense.intSum, Function.comp_def, h.zero, h'.zero, add_zero]
  const_mul := by
    intro c f hc
    simp only [SqueezeSense.intSum, Function.comp_def, h.const_mul c _ hc, h'.const_mul c _ hc,
      mul_add]
  add_le := by
    intro f g
    unfold SqueezeSense.intSum
    rw [add_add_add_comm]
    exact add_le_add (h.add_le _ _) (h'.add_le _ _)

theorem iterInt (h : Lower I) (n : ℕ) : Lower (SqueezeSense.iterInt I n) := by
  induction n with
  | zero =>
    exact ⟨fun hfg => hfg [], rfl, fun c f _ => rfl, fun f g => le_rfl⟩
  | succ n ih =>
    constructor
    · intro f g hfg
      rw [SqueezeSense.iterInt, SqueezeSense.iterInt]
      exact h.mono fun x => ih.mono fun l => hfg (x :: l)
    · simp only [SqueezeSense.iterInt, ih.zero, h.zero]
    · intro c f hc
      simp only [SqueezeSense.iterInt, ih.const_mul c _ hc, h.const_mul c _ hc]
    · intro f g
      simp only [SqueezeSense.iterInt]
      exact (h.add_le _ _).trans (h.mono fun _ => ih.add_le _ _)

theorem intList (h : Lower I) : Lower (SqueezeSense.intList I) where
  mono := fun hfg => ENNReal.tsum_le_tsum fun n => (h.iterInt n).mono hfg
  zero := by
    have H (n : ℕ) := (h.iterInt n).zero
    simp only [SqueezeSense.intList, H, tsum_zero]
  const_mul := by
    intro c f hc
    have H (n : ℕ) := (h.iterInt n).const_mul c f hc
    simp only [SqueezeSense.intList, H, ENNReal.tsum_mul_left]
  add_le := by
    intro f g
    unfold SqueezeSense.intList
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun n => (h.iterInt n).add_le f g

end Lower

theorem lower_lintegral [MeasurableSpace X] (μ : Measure X) :
    Lower (fun g : X → ENNReal => ∫⁻ x, g x ∂μ) :=
  ⟨fun h => lintegral_mono h, lintegral_zero, fun c f hc => lintegral_const_mul' c f hc,
    fun f g => le_lintegral_add f g⟩

theorem lower_intE2 : Lower intE2 := lower_lintegral volume
theorem lower_uInt : Lower uInt := lower_intE2.intList
theorem lower_tInt : Lower tInt := (lower_intE2.intSum lower_uInt).intList
theorem lower_fInt : Lower fInt := (lower_intE2.intSum lower_tInt).intList

/-- Split off the empty transcript and integrate the first symbol. The
sum over remaining lengths can move inside the lower integral as an upper bound. -/
theorem intList_cons_le (h : Lower I) (g : List X → ENNReal) :
    intList I g ≤ g [] + I (fun x => intList I fun l => g (x :: l)) := by
  unfold intList
  rw [tsum_eq_zero_add' (f := fun n => iterInt I n g) ENNReal.summable]
  simp only [iterInt]
  exact add_le_add le_rfl (h.tsum_le (fun n x => iterInt I n fun l => g (x :: l)))

theorem uInt_cons_le (g : List E2 → ENNReal) :
    uInt g ≤ g [] + intE2 (fun x => uInt fun l => g (x :: l)) :=
  intList_cons_le lower_intE2 g

theorem tInt_cons_le (g : List TOut → ENNReal) :
    tInt g ≤ g [] + (intE2 (fun x => tInt fun l => g (.inl x :: l)) +
      uInt (fun y => tInt fun l => g (.inr y :: l))) :=
  intList_cons_le (lower_intE2.intSum lower_uInt) g

theorem fInt_cons_le (g : List FOut → ENNReal) :
    fInt g ≤ g [] + (intE2 (fun x => fInt fun l => g (.inl x :: l)) +
      tInt (fun y => fInt fun l => g (.inr y :: l))) :=
  intList_cons_le (lower_intE2.intSum lower_tInt) g

end SqueezeSense
end

-- UnitLinear
section
namespace SqueezeSense
open MeasureTheory
namespace UnitLinear

/-- Node kernels are normalised with respect to Lebesgue measure. No regularity is
required for the map from an observation to the next tree. -/
private structure Law (K : ℝ → E2 → ℝ) : Prop where
  meas : Measurable (Function.uncurry K)
  cont : ∀ y, Continuous (fun m => K m y)
  nonneg : ∀ m y, 0 ≤ K m y
  total : ∀ m, intE2 (fun y => ENNReal.ofReal (K m y)) = 1

private lemma Law.mass {K : ℝ → E2 → ℝ} (hK : Law K) (m : ℝ) :
    Integrable (K m) volume ∧ (∫ y, K m y) = 1 := by
  have hm : Measurable (K m) := hK.meas.comp (measurable_const.prodMk measurable_id)
  have hp : 0 ≤ᵐ[volume] K m := ae_of_all _ (hK.nonneg m)
  have he := hK.total m
  unfold intE2 at he
  exact ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).2 (by rw [he]; simp)⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable, he, ENNReal.toReal_one]⟩

private lemma Law.mixture {K : ℝ → E2 → ℝ} (hK : Law K) (p f : ℝ → ℝ)
    (hp : Continuous p) (hf : Continuous f) :
    Integrable (fun y => ∫ x, f (p x) * K (p x) y ∂(ampLaw : Measure ℝ)) volume ∧
    (∫ y, ∫ x, f (p x) * K (p x) y ∂(ampLaw : Measure ℝ)) =
      ∫ x, f (p x) ∂(ampLaw : Measure ℝ) := by
  let F := fun (x : ℝ) (y : E2) => f (p x) * K (p x) y
  have hF : Measurable (Function.uncurry F) :=
    ((hf.comp hp).measurable.comp measurable_fst).mul
      (hK.meas.comp ((hp.measurable.comp measurable_fst).prodMk measurable_snd))
  have hI : Integrable (Function.uncurry F) ((ampLaw : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hK.mass (p x)).1.const_mul (f (p x)), ?_⟩
    have he (x : ℝ) : (∫ y, ‖F x y‖) = ‖f (p x)‖ := by
      simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _ _)]
      rw [integral_const_mul, (hK.mass (p x)).2, mul_one]
    simp only [Function.uncurry, he]
    exact (hf.comp hp).norm.integrableOn_Icc
  refine ⟨hI.integral_prod_right, (integral_integral_swap (f := F) hI).symm.trans ?_⟩
  simp only [F, integral_const_mul, (hK.mass _).2, mul_one]

private noncomputable def mass (p q : ℝ → ℝ) (r a b c : ℝ) (f : ℝ → ℝ) : ℝ :=
  a * (∫ x, f (p x) ∂(ampLaw : Measure ℝ)) + b * (∫ x, f (q x) ∂(ampLaw : Measure ℝ)) - c * f r

private lemma conserve {K : ℝ → E2 → ℝ} (hK : Law K) (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) (r a b c : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun y => mass p q r a b c (fun m => f m * K m y)) volume ∧
    (∫ y, mass p q r a b c (fun m => f m * K m y)) = mass p q r a b c f := by
  obtain ⟨h₁, e₁⟩ := hK.mixture p f hp hf
  obtain ⟨h₂, e₂⟩ := hK.mixture q f hq hf
  obtain ⟨hi, he⟩ := hK.mass r
  have hL : Integrable (fun y => a * (∫ x, f (p x) * K (p x) y ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, f (q x) * K (q x) y ∂(ampLaw : Measure ℝ))) volume :=
    (h₁.const_mul a).add (h₂.const_mul b)
  have hR := (hi.const_mul (f r)).const_mul c
  refine ⟨hL.sub hR, ?_⟩
  unfold mass
  rw [integral_sub hL hR, integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul,
     integral_const_mul b, integral_const_mul c, integral_const_mul (f r), he, mul_one, e₁, e₂]

private lemma coin_law : Law (fun _ => coinDens) := by
  have hm (i : Fin 2) : Measurable fun y : E2 => y i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable
  have hc : Measurable coinDens := by
    unfold coinDens
    exact Measurable.ite ((measurableSet_le measurable_const (hm 0)).inter
      ((measurableSet_le (hm 0) measurable_const).inter
        ((measurableSet_le measurable_const (hm 1)).inter
          (measurableSet_le (hm 1) measurable_const)))) measurable_const measurable_const
  refine ⟨hc.comp measurable_snd, fun _ => continuous_const, ?_, fun _ => coin_total⟩
  intros
  unfold coinDens
  split <;> norm_num

private lemma gauss_law (z : ℝ) (hz : 1 ≤ z) (a b : ℝ) :
    Law (fun m => g2 (vec2 (m*a) (m*b)) (vz z)) := by
  have hm : Continuous (fun m : ℝ => vec2 (m*a) (m*b)) := by
    unfold vec2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun m : ℝ => ![m*a,m*b]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hv : 0 < vz z := by
    have : 0 < z := by linarith
    unfold vz
    positivity
  refine ⟨?_, ?_, ?_, fun m => gauss_total _ _ hv⟩
  · apply Continuous.measurable
    change Continuous (fun x : ℝ × E2 => g2 (vec2 (x.1*a) (x.1*b)) (vz z) x.2)
    unfold g2
    exact continuous_const.mul
      ((((continuous_snd.sub (hm.comp continuous_fst)).norm.pow 2).neg.div_const _).rexp)
  · intro y
    unfold g2
    exact continuous_const.mul ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)
  · intros; unfold g2; positivity

variable {Φ : (ℝ → ℝ) → ℝ} {v : ℝ}
private def Good (Φ : (ℝ → ℝ) → ℝ) (v : ℝ) (U : UTree) : Prop :=
    ∀ (f : ℝ → ℝ), Continuous f → (∀ l : List E2, 0 ≤ Φ (fun m => f m * U.dens v m l)) →
      0 ≤ Φ f ∧ uInt (fun l => ENNReal.ofReal (Φ (fun m => f m * U.dens v m l))) ≤
        ENNReal.ofReal (Φ f)

private lemma step (h₀ : Φ (fun _ => 0) = 0)
    (hΦ : ∀ (K : ℝ → E2 → ℝ), Law K → ∀ (f : ℝ → ℝ), Continuous f →
      Integrable (fun y => Φ (fun m => f m * K m y)) volume ∧
      (∫ y, Φ (fun m => f m * K m y)) = Φ f)
    (U : UTree) (K : ℝ → E2 → ℝ) (hK : Law K) (N : E2 → UTree)
    (he : ∀ m, U.dens v m [] = 0)
    (hn : ∀ m y l, U.dens v m (y::l) = K m y * (N y).dens v m l)
    (ih : ∀ y, Good Φ v (N y)) : Good Φ v U := by
  intro f hf h
  let F := fun y m => f m * K m y
  have eq (y : E2) (l : List E2) :
      (fun m => f m * U.dens v m (y::l)) =
      (fun m => F y m * (N y).dens v m l) := by
    funext m
    rw [hn, ← mul_assoc]
  have hh (y : E2) := ih y (F y) (hf.mul (hK.cont y))
    (fun l => (eq y l) ▸ h (y::l))
  have hpos : ∀ y, 0 ≤ Φ (F y) := fun y => (hh y).1
  obtain ⟨hint, hsum⟩ := hΦ K hK f hf
  constructor
  · rw [← hsum]
    exact integral_nonneg hpos
  · refine (uInt_cons_le _).trans ?_
    simp only [he, mul_zero, h₀, ENNReal.ofReal_zero, zero_add, eq]
    refine (lower_intE2.mono (fun y => (hh y).2)).trans ?_
    unfold intE2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos), hsum]

/-- A nonnegative terminal payoff coming from a signed linear combination
of signal laws is bounded by its starting signed mass. The inductive
claim also establishes nonnegativity after each partial transcript. -/
private theorem good (z : ℝ) (hz : 1 ≤ z) (p q : ℝ → ℝ) (hp : Continuous p)
    (hq : Continuous q) (r a b c : ℝ) (U : UTree) :
    Good (mass p q r a b c) (vz z) U := by
  have h₀ : mass p q r a b c (fun _ => 0) = 0 := by simp [mass]
  have hΦ := fun K (hK : Law K) => conserve hK p q hp hq r a b c
  induction U with
  | leaf =>
      intro f _ h
      refine ⟨by simpa [UTree.dens] using h [], (uInt_cons_le _).trans ?_⟩
      simp only [UTree.dens, mul_one, mul_zero, h₀, ENNReal.ofReal_zero, lower_uInt.zero,
        lower_intE2.zero, add_zero, le_refl]
  | coin N ih =>
    exact step h₀ hΦ _ _ coin_law N (fun _ => rfl) (fun _ _ _ => rfl) ih
  | exp d a' b' N ih =>
    exact step h₀ hΦ _ _ (gauss_law z hz a' b') N (fun _ => rfl) (fun _ _ _ => rfl) ih

end UnitLinear

theorem unit_linear (z : ℝ) (hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r a b c : ℝ)
    (h : ∀ ys : List E2, 0 ≤
      a * (∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)) - c * U.dens (vz z) r ys) :
    uInt (fun ys => ENNReal.ofReal (
      a * (∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
      b * (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)) - c * U.dens (vz z) r ys)) ≤
      ENNReal.ofReal (a + b - c) := by
  have ht := UnitLinear.good z hz p q hp hq r a b c U (fun _ => 1) continuous_const
    (fun ys => by simpa only [UnitLinear.mass, one_mul] using h ys)
  simpa [UnitLinear.mass, integral_const, probReal_univ] using ht.2
end SqueezeSense
end

-- UnitMixture
section
namespace SqueezeSense
open MeasureTheory

private lemma unit_abs_bound {P Q R δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : 4*δ*R^2 ≤ P*Q) :
    |P-Q| ≤ (1+δ)*(P+Q) - 4*δ*R := by
  have h₁ : 4*δ*R ≤ δ*P+Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*P-Q)]
  have h₂ : 4*δ*R ≤ δ*Q+P := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*Q-P)]
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hδ hP, mul_nonneg hδ hQ]

theorem unit_mix_overlap (z : ℝ) (U : UTree) (hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r M δ : ℝ)
    (hmid : ∀ x : ℝ, (p x + q x)/2 = r)
    (hM : ∀ x ∈ Set.Icc (1/2 : ℝ) (3/2), (p x - q x)^2 ≤ M)
    (hδ : δ = Real.exp (-(5/2) * z^2 * M)/4) (ys : List E2) :
    |(∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) -
     (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ))| ≤
    (1+δ)*((∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
           (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ))) -
    4*δ*U.dens (vz z) r ys := by
  let μ : Measure ℝ := ampLaw
  let P := fun x => U.dens (vz z) (p x) ys
  let Q := fun x => U.dens (vz z) (q x) ys
  let R := U.dens (vz z) r ys
  have hP : Integrable P μ := ((unit_dens_continuous (vz z) U ys).comp hp).integrableOn_Icc
  have hQ : Integrable Q μ := ((unit_dens_continuous (vz z) U ys).comp hq).integrableOn_Icc
  have ha : ∀ᵐ x ∂μ, x ∈ Set.Icc (1/2 : ℝ) (3/2) :=
    ae_restrict_mem measurableSet_Icc
  have hd : 0 ≤ δ := by rw [hδ]; positivity
  have he : ∀ᵐ x ∂μ, |P x - Q x| ≤ (1+δ)*(P x + Q x) - 4*δ*R := by
    filter_upwards [ha] with x hx
    apply unit_abs_bound (unit_dens_nonneg _ _ _ _) (unit_dens_nonneg _ _ _ _)
      (unit_dens_nonneg _ _ _ _) hd
    have hu := unit_dens_pair z (p x) (q x) M (hM x hx) U 0 le_rfl hU ys
    rw [hmid, sub_zero, mul_one] at hu
    have h4 : 4*δ = Real.exp (-(5/2) * z^2 * M) := by rw [hδ]; ring
    rw [h4]
    exact hu
  change |(∫ x, P x ∂μ) - (∫ x, Q x ∂μ)| ≤
    (1+δ)*((∫ x, P x ∂μ) + (∫ x, Q x ∂μ)) - 4*δ*R
  rw [← integral_sub hP hQ]
  refine (abs_integral_le_integral_abs).trans ?_
  have hc : Integrable (fun _ => 4*δ*R) μ := integrable_const _
  have hab := (hP.add hQ).const_mul (1+δ)
  refine (integral_mono_ae (hP.sub hQ).abs (hab.sub hc) he).trans ?_
  change (∫ x, (1+δ)*(P+Q) x - 4*δ*R ∂μ) ≤ _
  rw [integral_sub hab hc, integral_const_mul, Pi.add_def, integral_add hP hQ, integral_const,
    probReal_univ, one_smul]

theorem unit_l41_nonneg (z : ℝ) (_hz : 1 ≤ z) (U : UTree)
    (x : Fin 1 → Bool) (ys : List E2) :
    0 ≤ pHTUnit (vz z) U x ys :=
  integral_nonneg (fun _ => unit_dens_nonneg _ _ _ _)

/-- Linear majorant for the weighted sum of average mass and absolute bias.
The subtracted density is the same for every value of the random amplitude. -/
theorem unit_mix (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (r M δ : ℝ)
    (hmid : ∀ x : ℝ, (p x + q x)/2 = r)
    (hM : ∀ x ∈ Set.Icc (1/2 : ℝ) (3/2), (p x - q x)^2 ≤ M)
    (hδ : δ = Real.exp (-(5/2) * z^2 * M)/4)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uInt (fun ys => ENNReal.ofReal
      (a * (((∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) +
             (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)))/2) +
       b * (|(∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)) -
             (∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ))|/2))) ≤
    ENNReal.ofReal (a + b * (1 - δ)) := by
  let P := fun ys => ∫ x, U.dens (vz z) (p x) ys ∂(ampLaw : Measure ℝ)
  let Q := fun ys => ∫ x, U.dens (vz z) (q x) ys ∂(ampLaw : Measure ℝ)
  let R := fun ys => U.dens (vz z) r ys
  let w := (a+b*(1+δ))/2
  let c := 2*b*δ
  have h₀ (ys : List E2) :
      0 ≤ a * ((P ys + Q ys)/2) + b * (|P ys - Q ys|/2) := by
    have hP : 0 ≤ P ys := integral_nonneg fun _ => unit_dens_nonneg _ _ _ _
    have hQ : 0 ≤ Q ys := integral_nonneg fun _ => unit_dens_nonneg _ _ _ _
    positivity
  have h₁ (ys : List E2) :
      a * ((P ys + Q ys)/2) + b * (|P ys - Q ys|/2) ≤
        w * P ys + w * Q ys - c * R ys := by
    have hd : |P ys - Q ys| ≤ (1+δ)*(P ys + Q ys) - 4*δ*R ys :=
      unit_mix_overlap z U hU p q hp hq r M δ hmid hM hδ ys
    dsimp only [w, c]
    linarith only [mul_le_mul_of_nonneg_left hd hb]
  refine le_trans ?_ ((unit_linear z hz U hU p q hp hq r w w c
    (fun ys => (h₀ ys).trans (h₁ ys))).trans ?_)
  · exact lower_uInt.mono fun ys => ENNReal.ofReal_le_ofReal (h₁ ys)
  · apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by dsimp [w,c]; ring)

theorem unit_l31 (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uInt (fun ys => ENNReal.ofReal
      (a * ((pParityUnit (vz z) U (fun _ => false) ys +
             pParityUnit (vz z) U (fun _ => true) ys)/2) +
       b * (|pParityUnit (vz z) U (fun _ => false) ys -
             pParityUnit (vz z) U (fun _ => true) ys|/2))) ≤
    ENNReal.ofReal (a + b * (1 - Real.exp (-5*z^2/2)/4)) := by
  have h := unit_mix z hz U hU (fun _ => 0) (fun _ => 1) continuous_const continuous_const
    (1/2) 1 (Real.exp (-5*z^2/2)/4) (by intro; norm_num) (by intros; norm_num)
    (by congr 2; ring) a b ha hb
  simpa [pParityUnit, bit, integral_const, probReal_univ] using h

theorem unit_l41 (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uInt (fun ys => ENNReal.ofReal
      (a * ((pHTUnit (vz z) U (fun _ => false) ys +
             pHTUnit (vz z) U (fun _ => true) ys)/2) +
       b * (|pHTUnit (vz z) U (fun _ => false) ys -
             pHTUnit (vz z) U (fun _ => true) ys|/2))) ≤
    ENNReal.ofReal (a + b * (1 - Real.exp (-45*z^2/2)/4)) := by
  have h := unit_mix z hz U hU (fun x => x) (fun x => -x) continuous_id continuous_id.neg
    0 9 (Real.exp (-45*z^2/2)/4) (by intro; ring)
    (by intro x hx; nlinarith [hx.1, hx.2]) (by congr 2; ring) a b ha hb
  simpa [pHTUnit, sgn] using h

end SqueezeSense
end

-- UnitWrappers
section
namespace SqueezeSense

private theorem unit_sum_bool (f : (Fin 1 → Bool) → ℝ) :
    (∑ x, f x) = f (fun _ => false) + f (fun _ => true) := by
  let e : (Fin 1 → Bool) ≃ Bool :=
    ⟨fun x => x 0, fun b _ => b,
      fun x => funext fun i => congrArg x (Subsingleton.elim 0 i), fun _ => rfl⟩
  simpa [e, add_comm] using
    (Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun x => congrArg f (e.left_inv x).symm))

private theorem unit_walsh_pos {X : Type} (p : (Fin 1 → Bool) → X → ℝ) (y : X)
    (hp : ∀ x, 0 ≤ p x y) :
    |walsh p (fun _ => false) y| = (p (fun _ => false) y + p (fun _ => true) y)/2 := by
  simp only [walsh, avgAll, unit_sum_bool, walshSign_product, Fin.prod_univ_one,
    Bool.false_eq_true, if_false, one_mul, pow_one]
  exact abs_of_nonneg (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))

private theorem unit_walsh_neg {X : Type} (p : (Fin 1 → Bool) → X → ℝ) (y : X) :
    |walsh p (fun _ => true) y| = |p (fun _ => false) y - p (fun _ => true) y|/2 := by
  simp [walsh, avgAll, unit_sum_bool, walshSign_product, sgn, abs_div,
    sub_eq_add_neg]

theorem of_unit_mixture_parity : L31 := by
  intro z hz U hU
  let p := pParityUnit (vz z) U
  have hP (y : List E2) (x : Fin 1 → Bool) : 0 ≤ p x y := unit_dens_nonneg _ _ _ _
  refine le_trans ?_ ((unit_l31 z hz U hU (1/2) (1/2) (by norm_num) (by norm_num)).trans ?_)
  · apply lower_uInt.mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    change localF p y ≤ _
    rw [localF_eq_avgWalsh p y (hP y), avgAll, unit_sum_bool, unit_walsh_pos p y (hP y),
      unit_walsh_neg]
    unfold p
    exact le_of_eq (by ring)
  · apply ENNReal.ofReal_le_ofReal
    linarith [Real.add_one_le_exp (-(1/12) * Real.exp (-5*z^2/2)), Real.exp_pos (-5*z^2/2)]

theorem of_unit_mixture_testing : L41 := by
  intro z hz U hU σ
  have hfalse := unit_l41 z hz U hU 1 0 zero_le_one le_rfl
  have htrue := unit_l41 z hz U hU 0 1 le_rfl zero_le_one
  let p := pHTUnit (vz z) U
  have hP (y : List E2) : ∀ x, 0 ≤ p x y := fun x => unit_l41_nonneg z hz U x y
  have hσ : σ = fun _ => σ 0 := funext fun i => congrArg σ (Subsingleton.elim i 0)
  rw [hσ]
  cases σ 0 with
  | false =>
    have he (y : List E2) := unit_walsh_pos (pHTUnit (vz z) U) y (hP y)
    simp only [he]
    simpa [hw] using hfalse
  | true =>
    simp only [unit_walsh_neg]
    have hh : hw (fun _ : Fin 1 => true) = 1 := by simp [hw]
    rw [hh, Nat.cast_one, mul_one]
    refine le_trans ?_ (le_trans htrue ?_)
    · simp only [one_mul, zero_mul, zero_add, le_refl]
    apply ENNReal.ofReal_le_ofReal
    linarith [Real.add_one_le_exp (-(1/6) * Real.exp (-45*z^2/2)), Real.exp_pos (-45*z^2/2)]

theorem of_unit_mixture_weighted : HTWeightedUnit := by
  intro z hz U hU a b ha hb
  refine le_trans ?_ ((unit_l41 z hz U hU a b ha hb).trans ?_)
  · apply lower_uInt.mono
    intro y
    rw [unit_walsh_pos _ _ (fun x => unit_l41_nonneg z hz U x y), unit_walsh_neg]
  · apply ENNReal.ofReal_le_ofReal
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
    unfold gammaZ
    have hm := Real.exp_le_exp.mpr (show -25*z^2 ≤ -45*z^2/2 by nlinarith [sq_nonneg z])
    linarith [Real.add_one_le_exp (-(Real.exp (-25*z^2)/30)), Real.exp_pos (-25*z^2)]

end SqueezeSense
end


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0) (σ : Fin 1 → Bool) :
    uInt (fun ys => ENNReal.ofReal |walsh (pHTUnit (vz z) U) σ ys|) ≤
      ENNReal.ofReal (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2) * hw σ)) := by
  exact (of_unit_mixture_testing) z hz U hU σ
