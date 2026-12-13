-- Prove2me | solution 1 for SqueezeSense.lemma_48
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:37:04.98953+00:00
-- url     : https://prove2.me/submissions/16ec5b4b-062a-4b50-ac26-d440bb20ee0b

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

namespace SqueezeSense
open MeasureTheory ProbabilityTheory

def L27 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (τ : ℕ) (_hτ : 1 ≤ τ)
    (a b : Fin τ → Fin T → ℝ) (_hab : ∀ i j, a i j ^ 2 + b i j ^ 2 ≤ 1), avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
        ediff
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ => ((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ =>
              ((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))) ≤
      (τ : ENNReal) *
        ⨆ (a' : Fin T → ℝ) (b' : Fin T → ℝ) (_ : ∀ j, a' j ^ 2 + b' j ^ 2 ≤ 1),
          avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
            ediff
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ)))
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))

def L31 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0), uInt (fun ys => ENNReal.ofReal (localF (pParityUnit (vz z) U) ys)) ≤
      ENNReal.ofReal (Real.exp (-(1 / 12) * Real.exp (-5 * z ^ 2 / 2)))

def L40 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z) (c : ℕ) (_hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (_hpq : MatchingMarginals (T - c) p q)
    (B : TTree) (_hB : B.IsTTimeTree T) (l : List TOut), ediff (B.leafLaw (vz z) (htLaw p) l) (B.leafLaw (vz z) (htLaw q) l) ≤
      ENNReal.ofReal (l1Dist p q *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => T - c < hw s),
          B.walshProdHT (vz z) (extendBits s) 0 l)

def L41 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0) (σ : Fin 1 → Bool), uInt (fun ys => ENNReal.ofReal |walsh (pHTUnit (vz z) U) σ ys|) ≤
      ENNReal.ofReal (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2) * hw σ))

def L42 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) (_hw' : ∀ j, ‖w j‖ ≤ 1) (_hr : 2 ≤ r), eLpNorm (Br z r w) 1 volume ≤
      ENNReal.ofReal (3 * z * r * (0.91 : ℝ) ^ r + Real.exp (-(r : ℝ) ^ 2 / 2))

def L43 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) (_hw' : ∀ j, ‖w j‖ ≤ 1) (_hr : 1 ≤ r), eLpNorm (Br z r w) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2)))

def L44 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (r : ℕ) (_hr : 2 ≤ r), min (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2)))
        (3 * z * r * (0.91 : ℝ) ^ r + Real.exp (-(r : ℝ) ^ 2 / 2)) ≤
      Real.exp (-(Real.exp (-25 * z ^ 2)) * r / 30)

def L45 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (t : ℕ) (_ht : 2 ≤ t) (a d : Fin t → ℝ)
    (_had : ∀ j, a j ^ 2 + d j ^ 2 ≤ 1) (σ : Fin t → Bool), eLpNorm (walsh (pHT (vz z) a d) σ) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-25 * z ^ 2)) * hw σ / 30))

def L46 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z), (∀ U : UTree, U.Valid 1 1 0 → ∀ σ : Fin 1 → Bool,
      uInt (fun ys => ENNReal.ofReal |walsh (pHTUnit (vz z) U) σ ys|) ≤
        ENNReal.ofReal (Real.exp (-gammaZ z * hw σ))) ∧
    (∀ (t : ℕ), 2 ≤ t → ∀ a d : Fin t → ℝ, (∀ j, a j ^ 2 + d j ^ 2 ≤ 1) → ∀ σ : Fin t → Bool,
      eLpNorm (walsh (pHT (vz z) a d) σ) 1 volume ≤
        ENNReal.ofReal (Real.exp (-gammaZ z * hw σ))) ∧
    intE2 (fun y => ENNReal.ofReal (coinDens y)) ≤ ENNReal.ofReal (Real.exp (-gammaZ z * 0))

def L47 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z) (c : ℕ) (_hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (_hpq : MatchingMarginals (T - c) p q)
    (B : TTree) (_hB : B.IsTTimeTree T), (1 / 2 : ENNReal) * tInt (fun l => ediff (B.leafLaw (vz z) (htLaw p) l) (B.leafLaw (vz z) (htLaw q) l)) ≤
      ENNReal.ofReal (l1Dist p q / 2 * (∑ r ∈ Finset.range c, (T.choose r : ℝ)) *
        Real.exp (-gammaZ z * ((T : ℝ) - c + 1)))

def L48 : Prop :=
  ∀ (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z) (c : ℕ) (_hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (_hpq : MatchingMarginals (T - c) p q)
    (_hne : p ≠ q) (n : ℕ) (F : FTree T Bool) (_hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (_hp : (2 / 3 : ENNReal) ≤ F.succProb (vz z) (htLaw p) (fun a => !a))
    (_hq : (2 / 3 : ENNReal) ≤ F.succProb (vz z) (htLaw q) (fun a => a)), 2 / (3 * l1Dist p q) * (∑ r ∈ Finset.range c, (T.choose r : ℝ))⁻¹ *
        Real.exp (Real.exp (-25 * z ^ 2) * ((T : ℝ) - c + 1) / 30) ≤ n

end SqueezeSense

-- BlockBudget
section
namespace SqueezeSense
open MeasureTheory
def BlockBudget {T : ℕ} (z : ℝ)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (C : ℝ) : Prop :=
  ∀ B : TTree, B.IsTTimeTree T →
    ∀ (a : ENNReal) (b : (Fin T → Bool) → ENNReal), a ≠ ⊤ → (∀ s, b s ≠ ⊤) →
    tInt (fun l =>
      a * (∑ s ∈ nonzeroStrs T, ediff (B.leafLaw (vz z) (q s) l) (B.leafLaw (vz z) (q (zeroStr T)) l)) +
      ∑ s, b s * B.leafLaw (vz z) (q s) l) ≤
    a * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) + ∑ s, b s
end SqueezeSense
end

-- RowBudget
section
namespace SqueezeSense
def RowBudget {T : ℕ} {X : Type} (I : (X → ENNReal) → ENNReal)
    (P : (Fin T → Bool) → X → ENNReal) (τ : ℕ) (C : ℝ) : Prop :=
  ∀ (a : ENNReal) (b : (Fin T → Bool) → ENNReal), a ≠ ⊤ → (∀ s, b s ≠ ⊤) →
    I (fun y =>
      a * (∑ s ∈ nonzeroStrs T, ediff (P s y) (P (zeroStr T) y)) +
      ∑ s, b s * P s y) ≤
    a * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) * τ + ∑ s, b s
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

-- GameStep
section
namespace SqueezeSense
def GameStep : Prop :=
  ∀ {T : ℕ}, 1 ≤ T → ∀ {X : Type} {I : (X → ENNReal) → ENNReal}, Lower I →
  ∀ {P : (Fin T → Bool) → X → ENNReal} {τ : ℕ} {C : ℝ}, RowBudget I P τ C →
  ∀ (a : ENNReal) (b : (Fin T → Bool) → ENNReal) (r : ℕ),
    I (fun y => (∑ s ∈ nonzeroStrs T, 2 * max (a * P (zeroStr T) y) (b s * P s y)) +
      (a * P (zeroStr T) y) * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) * r) ≤
    (∑ s ∈ nonzeroStrs T, 2 * max a (b s)) +
      a * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) * ((τ+r:ℕ):ENNReal)
end SqueezeSense
end

-- GameEnd
section
namespace SqueezeSense
open MeasureTheory
def GameBound {T : ℕ} (z : ℝ) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (n : ℕ) (F : FTree T ((Fin T → Bool) → Bool)) : Prop :=
  fInt (fun l => ∑ s ∈ nonzeroStrs T,
    2 * max (F.leafLaw (vz z) (q (zeroStr T)) l) (F.leafLaw (vz z) (q s) l)) ≤
    2 * (nonzeroStrs T).card + 2 * (nonzeroStrs T).card * ENNReal.ofReal C * n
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

-- CondBudget
section
namespace SqueezeSense
open MeasureTheory
namespace CondRow
variable {T τ : ℕ}

private lemma avg_gap (hT : 1 ≤ T) (f : (Fin T → Bool) → ENNReal) (K : ENNReal) :
    avgNonzero (fun s => (1 / 2 : ENNReal) * f s) ≤ K ↔
      ∑ s ∈ nonzeroStrs T, f s ≤ 2 * (nonzeroStrs T).card * K := by
  have hc : ((nonzeroStrs T).card : ENNReal) = (2 : ENNReal)^T - 1 := by
    have hcard : (nonzeroStrs T).card = 2 ^ T - 1 := by
      rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    rw [hcard, ENNReal.natCast_sub]
    simp
  have hd : (2 : ENNReal)^T - 1 ≠ 0 :=
    (tsub_pos_of_lt (one_lt_pow₀ (by norm_num) (show T ≠ 0 by omega))).ne'
  have ht : (2 : ENNReal)^T - 1 ≠ ⊤ := by rw [← hc]; simp
  rw [avgNonzero, ← Finset.mul_sum, ENNReal.div_le_iff hd ht, one_div,
    ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff (by norm_num) (by simp), hc]
  exact iff_of_eq (congrArg _ (by ac_rfl))

private lemma tInt_direct (g : List TOut → ENNReal) :
    (∫⁻ y, g [.inl y]) ≤ tInt g := by
  have h := ENNReal.le_tsum
    (f := fun n => iterInt (intSum intE2 uInt) n g) 1
  exact le_trans le_self_add h

private lemma tInt_unit (g : List TOut → ENNReal) :
    (∫⁻ y, g [.inr [y]]) ≤ tInt g := by
  have h := ENNReal.le_tsum
    (f := fun n => iterInt (intSum intE2 uInt) n g) 1
  have hu := ENNReal.le_tsum
    (f := fun n => iterInt intE2 n (fun l => g [.inr l])) 1
  exact le_trans hu (le_trans le_add_self h)

private noncomputable def dens (z : ℝ) (a b : Fin T → ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (y : E2) : ENNReal :=
  ∫⁻ m, ENNReal.ofReal (g2 (vec2 (a ⬝ᵥ m) (b ⬝ᵥ m)) (vz z) y)
      ∂(q : Measure (Fin T → ℝ))

private lemma single (hT : 1 ≤ T) (z : ℝ) (a b : Fin T → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    ∃ (B : TTree) (l : E2 → List TOut), B.IsTTimeTree T ∧
      (∀ g : List TOut → ENNReal, (∫⁻ y, g (l y)) ≤ tInt g) ∧
      (∀ q y, B.leafLaw (vz z) q (l y) = dens z a b q y) := by
  by_cases h : 2 ≤ T
  · refine ⟨TTree.cond2 T a b (fun _ => .leaf), fun y => [.inl y], ?_, tInt_direct, ?_⟩
    · simpa [TTree.IsTTimeTree, TTree.Valid] using And.intro h hab
    intro q y
    simp [TTree.leafLaw, TTree.dens, dens, extendBlock, dotProduct]
  · obtain rfl : T = 1 := by omega
    let U := UTree.exp 1 (a 0) (b 0) (fun _ => .leaf)
    refine ⟨TTree.unit U (fun _ => .leaf), fun y => [.inr [y]], ?_, tInt_unit, ?_⟩
    · have hs : Real.sqrt (a 0 ^ 2 + b 0 ^ 2) ≤ 1 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, by simpa using hab 0⟩
      simp [U, TTree.IsTTimeTree, TTree.Valid, UTree.Valid, hs]
    intro q y
    simp [TTree.leafLaw, TTree.dens, UTree.dens, U, dens, extendBlock, dotProduct,
      mul_comm]

private lemma marginal_gap (hT : 1 ≤ T) (z : ℝ) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : BlockBudget z q C)
    (a b : Fin T → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y,
      ediff (dens z a b (q s) y) (dens z a b (q (zeroStr T)) y)) ≤ ENNReal.ofReal C := by
  obtain ⟨B,l,hBT,hi,he⟩ := single hT z a b hab
  have h := hB B hBT 1 (fun _ => 0) (by simp) (by simp)
  simp only [zero_mul, Finset.sum_const_zero, one_mul, add_zero] at h
  rw [avg_gap hT]
  refine le_trans ?_ ((hi _).trans h)
  simp only [he]
  exact lower_intE2.sum_le (nonzeroStrs T)
    (fun s y => ediff (dens z a b (q s) y) (dens z a b (q (zeroStr T)) y))

end CondRow
end SqueezeSense

namespace SqueezeSense
open MeasureTheory
namespace CondRow
variable {T τ : ℕ}

private noncomputable def shift (u w : Fin τ → Fin T → ℝ)
    (ms : Fin τ → Fin T → ℝ) : E2 :=
  vec2 (∑ i, u i ⬝ᵥ ms i) (∑ i, w i ⬝ᵥ ms i)

private lemma joint (z : ℝ) (u w : Fin τ → Fin T → ℝ) :
    Measurable (fun p : E2 × (Fin τ → Fin T → ℝ) =>
      ENNReal.ofReal (g2 (shift u w p.2) (vz z) p.1)) := by
  have h : Continuous (shift u w) := by
    unfold shift vec2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun ms : Fin τ → Fin T → ℝ => ∑ i, u i ⬝ᵥ ms i)
      unfold dotProduct
      fun_prop
    · change Continuous (fun ms : Fin τ → Fin T → ℝ => ∑ i, w i ⬝ᵥ ms i)
      unfold dotProduct
      fun_prop
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  unfold g2
  fun_prop

private lemma mixed {ι : Type} [Fintype ι] (S : Finset ι) (p : ι → E2 → ENNReal)
    (hm : ∀ s, Measurable (p s)) (hp : ∀ s, (∫⁻ y, p s y) = 1)
    (i : ι) (D : ENNReal)
    (hd : ∑ s ∈ S, (∫⁻ y, ediff (p s y) (p i y)) ≤ D)
    (a : ENNReal) (b : ι → ENNReal) (ha : a ≠ ⊤) (hb : ∀ s, b s ≠ ⊤) :
    intE2 (fun y => a * (∑ s ∈ S, ediff (p s y) (p i y)) +
        ∑ s, b s * p s y) ≤ a * D + ∑ s, b s := by
  have he (s : ι) : Measurable fun y => ediff (p s y) (p i y) :=
    ((hm s).sub (hm i)).add ((hm i).sub (hm s))
  have hm' (s : ι) : Measurable fun y => b s * p s y := measurable_const.mul (hm _)
  have hm'' : Measurable fun y => ∑ s, b s * p s y := Finset.measurable_sum _ (fun s _ => hm' s)
  unfold intE2
  rw [lintegral_add_right _ hm'', lintegral_const_mul' _ _ ha,
    lintegral_finsetSum _ (fun s _ => he s), lintegral_finsetSum _ (fun s _ => hm' s)]
  simp only [lintegral_const_mul' _ _ (hb _), hp, mul_one]
  exact add_le_add (mul_le_mul_right hd _) le_rfl

end CondRow

open CondRow in
theorem cond_budget (h27 : L27) {T : ℕ} (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : BlockBudget z q C) (τ : ℕ) (hτ : 2 ≤ τ)
    (u w : Fin τ → Fin T → ℝ) (huw : ∀ i j, u i j ^ 2 + w i j ^ 2 ≤ 1) :
    RowBudget intE2 (fun s y => ∫⁻ ms, ENNReal.ofReal
      (g2 (vec2 (∑ i, u i ⬝ᵥ ms i) (∑ i, w i ⬝ᵥ ms i)) (vz z) y)
        ∂(Measure.pi fun _ : Fin τ => (q s : Measure (Fin T → ℝ)))) τ C := by
  let μ := fun s => Measure.pi fun _ : Fin τ => (q s : Measure (Fin T → ℝ))
  have hμ (s) : IsProbabilityMeasure (μ s) := by unfold μ; infer_instance
  let p (s : Fin T → Bool) (y : E2) :=
    ∫⁻ ms, ENNReal.ofReal (g2 (shift u w ms) (vz z) y) ∂μ s
  have hm (s) : Measurable (p s) := by
    unfold p
    apply Measurable.lintegral_prod_right
    exact joint z u w
  have hp (s) : (∫⁻ y, p s y) = 1 := by
    have hpos : 0 < z := by linarith
    have hv : 0 < vz z := by unfold vz; positivity
    unfold p
    rw [lintegral_lintegral_swap (f := fun y ms => ENNReal.ofReal (g2 (shift u w ms) (vz z) y))
      (joint z u w).aemeasurable]
    have hg (ms) : (∫⁻ y, ENNReal.ofReal (g2 (shift u w ms) (vz z) y)) = 1 :=
      gauss_total _ _ hv
    simp only [hg, lintegral_const, measure_univ, mul_one]
  have hd : avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y,
      ediff (p s y) (p (zeroStr T) y)) ≤ (τ : ENNReal) * ENNReal.ofReal C := by
    refine (h27 T hT z hz q τ (by omega) u w huw).trans ?_
    exact mul_le_mul_right (iSup_le fun a => iSup_le fun b => iSup_le fun hab =>
      marginal_gap hT z q C hB a b hab) _
  rw [avg_gap hT] at hd
  intro a b ha hb
  refine (mixed _ p hm hp _ _ hd a b ha hb).trans_eq ?_
  ac_rfl

end SqueezeSense
end

-- Truncate
section
open MeasureTheory ProbabilityTheory

namespace SqueezeSense

lemma measurable_blocksToSeq (T : ℕ) : Measurable (blocksToSeq T) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold blocksToSeq
  split
  · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · exact measurable_const

lemma measurable_prefixBlocks {T N : ℕ} :
    Measurable fun b : Fin N → Fin T → ℝ =>
      blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0) := by
  apply (measurable_blocksToSeq T).comp
  apply measurable_pi_lambda
  intro j
  split
  · exact measurable_pi_apply _
  · exact measurable_const

/-- The law of a function of the first N blocks is unchanged on replacing the
infinite stream of independent blocks with a finite product and padding by zero. -/
theorem blockSignal_prefix {T N : ℕ} (hT : 1 ≤ T) (q : ProbabilityMeasure (Fin T → ℝ))
    (g : (ℕ → ℝ) → ENNReal) (hg : Measurable g)
    (localg : ∀ m m' : ℕ → ℝ, (∀ i, i < N * T → m i = m' i) → g m = g m') :
    (∫⁻ m, g m ∂blockSignal T q) =
      ∫⁻ b : Fin N → Fin T → ℝ, g (blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0))
        ∂Measure.pi (fun _ => (q : Measure (Fin T → ℝ))) := by
  have hproj : (Measure.infinitePi (fun _ : ℕ => (q : Measure (Fin T → ℝ)))).map
      (fun B (j : Fin N) => B j.val) = Measure.pi (fun _ : Fin N => (q : Measure (Fin T → ℝ))) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := Fin.val) Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have hprefix : Measurable fun b : Fin N → Fin T → ℝ =>
      g (blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0)) :=
    hg.comp measurable_prefixBlocks
  rw [blockSignal, lintegral_map hg (measurable_blocksToSeq T), ← hproj,
    lintegral_map hprefix
      (show Measurable (fun B : ℕ → Fin T → ℝ => fun j : Fin N => B j.val) by fun_prop)]
  refine lintegral_congr fun B => localg _ _ (fun i hi => ?_)
  have hj : i / T < N := (Nat.div_lt_iff_lt_mul hT).mpr hi
  simp [blocksToSeq, show 0 < T from hT, hj]

theorem htSignal_eq {T N : ℕ} (hT : 1 ≤ T) (p : PMF (Fin T → Bool))
    (g : (ℕ → ℝ) → ENNReal) (hg : Measurable g)
    (localg : ∀ m m' : ℕ → ℝ, (∀ i, i < N*T → m i = m' i) → g m = g m') :
    (∫⁻ m, g m ∂blockSignal T (htLaw p)) =
      ∫⁻ b : Fin N → Fin T → ℝ, g (blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0))
        ∂Measure.pi (fun _ => (htLaw p : Measure (Fin T → ℝ))) :=
  blockSignal_prefix hT (htLaw p) g hg localg

end SqueezeSense
end

-- FullLaw
section
namespace SqueezeSense
open MeasureTheory
noncomputable def fullLaw {T : ℕ} {α : Type} (F : FTree T α) (v : ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (k : ℕ) (l : List FOut) : ENNReal :=
  ∫⁻ m, ENNReal.ofReal (F.dens v m k l) ∂(blockSignal T q)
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

-- WalshFactor
section
namespace SqueezeSense
variable {a b t : ℕ}

noncomputable def walshCoeff (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) : ℝ :=
  avgAll fun x => walshSign x s * f x

noncomputable def walshAvg (f : (Fin t → Bool) → ℝ) : ℝ :=
  avgAll fun s => |walshCoeff f s|

theorem walshSign_append (x s : Fin a → Bool) (y r : Fin b → Bool) :
    walshSign (Fin.append x y) (Fin.append s r) = walshSign x s * walshSign y r := by
  simp only [walshSign_product]
  rw [Fin.prod_univ_add]
  simp

theorem avgAll_product (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) :
    avgAll f = avgAll g * avgAll h := by
  unfold avgAll
  rw [← Equiv.sum_comp (Fin.appendEquiv a b) f, Fintype.sum_prod_type]
  have h₁ (x : Fin a → Bool) (y : Fin b → Bool) : f (Fin.appendEquiv a b (x,y)) = g x * h y := he x y
  simp only [h₁, ← Finset.mul_sum, ← Finset.sum_mul, pow_add,
    div_mul_div_comm]

theorem walshCoeff_mul (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) (s : Fin a → Bool) (r : Fin b → Bool) :
    walshCoeff f (Fin.append s r) = walshCoeff g s * walshCoeff h r := by
  unfold walshCoeff
  apply avgAll_product
  intro x y
  rw [he, walshSign_append]
  ring

theorem walshAvg_mul (f : (Fin (a+b) → Bool) → ℝ)
    (g : (Fin a → Bool) → ℝ) (h : (Fin b → Bool) → ℝ)
    (he : ∀ x y, f (Fin.append x y) = g x * h y) :
    walshAvg f = walshAvg g * walshAvg h := by
  unfold walshAvg
  apply avgAll_product
  intro s r
  rw [walshCoeff_mul f g h he, abs_mul]

theorem walshAvg_const_mul (c : ℝ) (hc : 0 ≤ c) (f : (Fin t → Bool) → ℝ) :
    walshAvg (fun x => c * f x) = c * walshAvg f := by
  have he (s : Fin t → Bool) : walshCoeff (fun x => c * f x) s = c * walshCoeff f s := by
    simp only [walshCoeff, avgAll, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]
  simp only [walshAvg, avgAll, he, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, mul_div_assoc]

theorem walshAvg_zero (t : ℕ) : walshAvg (fun _ : Fin t → Bool => 0) = 0 := by
  simp [walshAvg, walshCoeff, avgAll]

theorem walshAvg_leaf : walshAvg (fun _ : Fin 0 → Bool => 1) = 1 := by
  simp [walshAvg, walshCoeff, avgAll, walshSign_product]

theorem walshAvg_localF {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) : walshAvg (fun x => p x y) = localF p y :=
  (localF_eq_avgWalsh p y hn).symm

end SqueezeSense
end

-- HTAlgebra
section
namespace SqueezeSense.HTLeaf

variable {T : ℕ}

private lemma ortho (x y : Fin T → Bool) :
    ∑ s, walshSign x s * walshSign y s = if x = y then (2:ℝ)^T else 0 := by
  split
  next h =>
    subst y
    have h1 (s : Fin T → Bool) : walshSign x s * walshSign x s = 1 := by
      unfold walshSign
      split <;> norm_num
    simp [h1]
  next h =>
    simp_rw [walshSign_product, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin T => Bool) (fun i b =>
      (if b then sgn (x i) else 1) * (if b then sgn (y i) else 1))]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy, sgn] at hi ⊢

private lemma inv_walsh (f : (Fin T → Bool) → ℝ) (x : Fin T → Bool) :
    ∑ s, walshSign x s * walshCoeff f s = f x := by
  simp only [walshCoeff, avgAll, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div,
    ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ortho, ite_mul, zero_mul]
  simp

private lemma map_coeff {X Y : Type} [Fintype X] [Fintype Y]
    (p : PMF X) (g : X → Y) (f : Y → ℝ) :
    ∑ x, (p x).toReal * f (g x) = ∑ y, ((p.map g) y).toReal * f y := by
  classical
  have hv (y : Y) : ((p.map g) y).toReal = ∑ x, if y = g x then (p x).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    · intro x _
      split <;> simp [PMF.apply_ne_top]
  simp_rw [hv, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
  simp

private lemma coeff_cancels {k : ℕ} (p q : PMF (Fin T → Bool)) (h : MatchingMarginals k p q)
    (s : Fin T → Bool) (hs : hw s ≤ k) :
    ∑ x, ((p x).toReal - (q x).toReal) * walshSign x s = 0 := by
  let S := (Finset.univ.filter fun i => s i)
  let g := fun x : Fin T → Bool => fun i : S => x i
  let f := fun y : S → Bool => ∏ i : S, sgn (y i)
  have hw' (x : Fin T → Bool) : walshSign x s = f (g x) := by
    rw [walshSign_product, ← Finset.prod_filter]
    exact (Finset.prod_attach S (fun i => sgn (x i))).symm
  have hm : p.map g = q.map g := h S hs
  simp_rw [hw', sub_mul, Finset.sum_sub_distrib, map_coeff p g f, hm, ← map_coeff q g f, sub_self]

theorem fourier_bound {k : ℕ} (p q : PMF (Fin T → Bool)) (h : MatchingMarginals k p q)
    (f : (Fin T → Bool) → ℝ) :
    |(∑ x, (p x).toReal * f x) - (∑ x, (q x).toReal * f x)| ≤
      l1Dist p q * ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => k < hw s),
        |walshCoeff f s| := by
  let c := fun s => ∑ x, ((p x).toReal - (q x).toReal) * walshSign x s
  have hex : (∑ x, (p x).toReal * f x) - (∑ x, (q x).toReal * f x) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => k < hw s), c s * walshCoeff f s := by
    rw [Finset.sum_filter]
    have he (s : Fin T → Bool) :
        (if k < hw s then c s * walshCoeff f s else 0) = c s * walshCoeff f s := by
      split
      · rfl
      next hn => simp [c, coeff_cancels p q h s (not_lt.mp hn)]
    simp_rw [he, c, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin T → Bool))) (f :=
      fun s x => ((p x).toReal - (q x).toReal) * walshSign x s * walshCoeff f s)]
    simp_rw [mul_assoc, ← Finset.mul_sum, inv_walsh, sub_mul, Finset.sum_sub_distrib]
  rw [hex, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
  unfold l1Dist
  apply Finset.sum_congr rfl
  intro x _
  rw [abs_mul]
  unfold walshSign
  split <;> simp

end SqueezeSense.HTLeaf
end

-- WalshTree
section
namespace SqueezeSense
open MeasureTheory

private theorem pwCoin (y : E2) : 0 ≤ coinDens y := by
  unfold coinDens
  split <;> norm_num

private theorem pwGauss (μ y : E2) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ g2 μ v y := by
  unfold g2
  positivity

private theorem pwUnit (U : UTree) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) (ys : List E2) :
    0 ≤ U.dens v m ys := by
  induction U generalizing ys with
  | leaf => cases ys <;> simp [UTree.dens]
  | coin next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (pwCoin y) (ih y ys)
  | exp d a b next ih =>
    cases ys with
    | nil => simp [UTree.dens]
    | cons y ys => exact mul_nonneg (pwGauss _ y hv) (ih y ys)

theorem pwDens_nonneg (B : TTree) {v : ℝ} (hv : 0 ≤ v) (m : ℕ → ℝ) (t : ℕ) (l : List TOut) :
    0 ≤ B.dens v m t l := by
  induction B generalizing t l with
  | leaf => cases l <;> simp [TTree.dens]
  | coin next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => exact mul_nonneg (pwCoin y) (ih y _ _)
      | inr ys => simp [TTree.dens]
  | cond2 u a b next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => rw [TTree.dens]; exact mul_nonneg (pwGauss _ y hv) (ih y _ _)
      | inr ys => simp [TTree.dens]
  | unit U next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens]
      | inr ys => exact mul_nonneg (pwUnit U hv _ ys) (ih ys _ _)

theorem pwDens_congr (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut)
    {m m' : ℕ → ℝ} (he : ∀ i, t ≤ i → m i = m' i) : B.dens v m t l = B.dens v m' t l := by
  induction B generalizing t l with
  | leaf => cases l <;> simp [TTree.dens]
  | coin next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => rw [TTree.dens,TTree.dens,ih y t l he]
      | inr ys => simp [TTree.dens]
  | cond2 u a b next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y =>
        rw [TTree.dens,TTree.dens,ih y (t+u) l (fun i hi => he i (by omega))]
        simp_rw [fun j : Fin u => he (t + j) (by omega)]
      | inr ys => simp [TTree.dens]
  | unit U next ih =>
    cases l with
    | nil => simp [TTree.dens]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens]
      | inr ys =>
        rw [TTree.dens,TTree.dens,he t le_rfl,ih ys (t+1) l (fun i hi => he i (by omega))]

private def pwStream {n : ℕ} (t : ℕ) (x : Fin n → Bool) (i : ℕ) : ℝ :=
  bit (extendBits x (i-t))

private lemma pwHead {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool) (j : Fin u) :
    pwStream t (Fin.append x y) (t + j) = bit (x j) := by
  have hj : (j : ℕ) < u + n := by omega
  simp only [pwStream, extendBits, Nat.add_sub_cancel_left, dif_pos hj]
  change bit (Fin.append x y (Fin.castAdd n j)) = _
  simp

private lemma pwTail {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (i : ℕ) (hi : t+u ≤ i) :
    pwStream t (Fin.append x y) i = pwStream (t+u) y i := by
  unfold pwStream extendBits
  by_cases hj : i - (t+u) < n
  · rw [dif_pos (by omega : i-t < u+n), dif_pos hj]
    have he : (⟨i-t, by omega⟩ : Fin (u+n)) = Fin.natAdd u (⟨i-(t+u), hj⟩ : Fin n) :=
      Fin.ext (by simp; omega)
    rw [he, Fin.append_right]
  · rw [dif_neg (by omega : ¬ i-t < u+n), dif_neg hj]

private theorem pwLocal (B : TTree) {v : ℝ} (hv : 0 ≤ v) (t n : ℕ)
    (hB : B.Valid ((t+n : ℕ) : ℝ) (t+n) t) (l : List TOut) :
    walshAvg (fun x : Fin n → Bool => B.dens v (pwStream t x) t l) = B.fProd v l := by
  induction B generalizing t n l with
  | leaf =>
    rw [TTree.Valid] at hB
    have hn : n = 0 := by omega
    subst n
    cases l <;> simp only [TTree.dens,TTree.fProd,walshAvg_leaf,walshAvg_zero]
  | coin next ih =>
    rw [TTree.Valid] at hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inl y =>
        simp only [TTree.dens,TTree.fProd]
        rw [walshAvg_const_mul _ (pwCoin y),ih y t n (hB y)]
      | inr ys => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
  | cond2 u a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨_, hu, _, _, hn⟩ := hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inr ys => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
      | inl y =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ n)
        have hb := hn y
        rw [← Nat.add_assoc] at hb
        rw [TTree.fProd, ← ih y (t+u) k hb l, ← walshAvg_localF (pParity v a b) y (fun _ => pwGauss _ _ hv)]
        apply walshAvg_mul
        intro x w
        rw [TTree.dens, pwDens_congr (next y) _ _ _ (pwTail t x w)]
        simp only [pParity, pwHead]
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hu, _, hn⟩ := hB
    cases l with
    | nil => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
    | cons o l =>
      cases o with
      | inl y => simp only [TTree.dens,TTree.fProd,walshAvg_zero]
      | inr ys =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
        have hb := hn ys
        rw [← Nat.add_assoc] at hb
        rw [TTree.fProd, ← ih ys (t+1) k hb l, ← walshAvg_localF (pParityUnit v U) ys (fun _ => pwUnit U hv _ ys)]
        apply walshAvg_mul
        intro x w
        have he := pwHead t x w 0
        simp only [Fin.val_zero, Nat.add_zero] at he
        rw [TTree.dens, he, pwDens_congr (next ys) _ _ _ (pwTail t x w)]
        rfl

theorem walshAvg_dens {T : ℕ} (B : TTree) (hB : B.IsTTimeTree T) {v : ℝ} (hv : 0 ≤ v)
    (l : List TOut) :
    walshAvg (fun x : Fin T → Bool => B.dens v (extendBlock (bitsToReal x)) 0 l) =
      B.fProd v l := by
  have he (x : Fin T → Bool) : extendBlock (bitsToReal x) = pwStream 0 x := by
    funext i
    simp only [extendBlock,pwStream,extendBits,Nat.sub_zero]
    split <;> rfl
  simp_rw [he]
  exact pwLocal B hv 0 T (by simpa [TTree.IsTTimeTree] using hB) l

end SqueezeSense
end

-- HTAppend
section
open MeasureTheory
namespace SqueezeSense.HTLeaf

/-- Independence of the amplitude vectors before and after a split point. -/
lemma amp_append {m n : ℕ} (f : (Fin (m+n) → ℝ) → ℝ)
    (g : (Fin m → ℝ) → ℝ) (h : (Fin n → ℝ) → ℝ)
    (he : ∀ a b, f (Fin.append a b) = g a * h b) :
    (∫ a, f a ∂ampBox (m+n)) = (∫ a, g a ∂ampBox m) * ∫ b, h b ∂ampBox n := by
  let μ := (ampLaw : Measure ℝ)
  have hp := measurePreserving_arrowCongr' (fun _ : Fin m ⊕ Fin n => μ) (fun _ : Fin (m+n) => μ)
    finSumFinEquiv (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)
  have hs := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => μ)
  unfold ampBox
  rw [← hp.integral_comp' f, ← hs.integral_comp', ← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← he x.1 x.2]
  apply congrArg f
  funext i
  change ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm x)
    (finSumFinEquiv.symm i) = _
  cases i using Fin.addCases with
  | left i => simp; rfl
  | right i => simp; rfl

lemma amp_one (f : ℝ → ℝ) :
    (∫ b : Fin 1 → ℝ, f (b 0) ∂ampBox 1) = ∫ x, f x ∂(ampLaw : Measure ℝ) := by
  exact (measurePreserving_piUnique (fun _ : Fin 1 => (ampLaw : Measure ℝ))).integral_comp' f

end SqueezeSense.HTLeaf
end

-- HTFactor
section
namespace SqueezeSense.HTLeaf
open MeasureTheory

private def stream {n : ℕ} (t : ℕ) (x : Fin n → Bool) (β : Fin n → ℝ) (i : ℕ) : ℝ :=
  extendBlock (signedAmp (x,β)) (i-t)

private lemma head {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (a : Fin u → ℝ) (b : Fin n → ℝ) (j : Fin u) :
    stream t (Fin.append x y) (Fin.append a b) (t + j) = sgn (x j) * a j := by
  have hj : (j : ℕ) < u + n := by omega
  simp only [stream, extendBlock, Nat.add_sub_cancel_left, dif_pos hj]
  change sgn (Fin.append x y (Fin.castAdd n j)) * Fin.append a b (Fin.castAdd n j) = _
  simp

private lemma tail {u n : ℕ} (t : ℕ) (x : Fin u → Bool) (y : Fin n → Bool)
    (a : Fin u → ℝ) (b : Fin n → ℝ) (i : ℕ) (hi : t+u ≤ i) :
    stream t (Fin.append x y) (Fin.append a b) i = stream (t+u) y b i := by
  unfold stream extendBlock
  by_cases hj : i - (t+u) < n
  · rw [dif_pos (by omega : i-t < u+n), dif_pos hj]
    have he : (⟨i-t, by omega⟩ : Fin (u+n)) = Fin.natAdd u (⟨i-(t+u), hj⟩ : Fin n) :=
      Fin.ext (by simp; omega)
    rw [he]
    simp only [signedAmp, Fin.append_right]
  · rw [dif_neg (by omega : ¬ i-t < u+n), dif_neg hj]

noncomputable def conditional {n : ℕ} (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut) (x : Fin n → Bool) : ℝ :=
  ∫ β, B.dens v (stream t x β) t l ∂ampBox n

lemma cond_split {u n : ℕ} (v : ℝ) (t : ℕ) (a b : Fin u → ℝ)
    (next : E2 → TTree) (o : E2) (l : List TOut)
    (x : Fin u → Bool) (y : Fin n → Bool) :
    conditional (.cond2 u a b next) v t (.inl o :: l) (Fin.append x y) =
      pHT v a b x o * conditional (next o) v (t+u) l y := by
  unfold conditional pHT
  apply amp_append
  intro β γ
  rw [TTree.dens, pwDens_congr (next o) _ _ _ (tail t x y β γ)]
  simp_rw [head, mul_comm (a _) (sgn _ * _), mul_comm (b _) (sgn _ * _)]

lemma unit_split {n : ℕ} (v : ℝ) (t : ℕ) (U : UTree)
    (next : List E2 → TTree) (o : List E2) (l : List TOut)
    (x : Fin 1 → Bool) (y : Fin n → Bool) :
    conditional (.unit U next) v t (.inr o :: l) (Fin.append x y) =
      pHTUnit v U x o * conditional (next o) v (t+1) l y := by
  unfold conditional pHTUnit
  rw [← amp_one]
  apply amp_append
  intro β γ
  have he := head t x y β γ 0
  simp only [Fin.val_zero, Nat.add_zero] at he
  rw [TTree.dens, he, pwDens_congr (next o) _ _ _ (tail t x y β γ)]

lemma bits_split {u n : ℕ} (s : ℕ → Bool) (t : ℕ) :
    (fun i : Fin (u+n) => s (t+i)) = Fin.append (fun i : Fin u => s (t+i))
      (fun i : Fin n => s (t+u+i)) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp
  | right i => simp [Nat.add_assoc]

private lemma coin_coeff {n : ℕ} (v : ℝ) (t : ℕ) (next : E2 → TTree) (o : E2) (l : List TOut)
    (s : Fin n → Bool) :
    |walshCoeff (conditional (.coin next) v t (.inl o :: l)) s| =
      coinDens o * |walshCoeff (conditional (next o) v t l) s| := by
  have ho : 0 ≤ coinDens o := by unfold coinDens; split <;> norm_num
  simp only [walshCoeff, avgAll, conditional, TTree.dens, integral_const_mul,
    mul_left_comm _ (coinDens o), ← Finset.mul_sum, mul_div_assoc, abs_mul, abs_of_nonneg ho]

/-- For a fixed transcript its likelihood factors before and after each
measurement. The independence of the amplitude sub-vectors is used only at
that fixed transcript. -/
private theorem factor (B : TTree) (v : ℝ) (s : ℕ → Bool) (t n : ℕ)
    (hB : B.Valid ((t+n : ℕ) : ℝ) (t+n) t) (l : List TOut) :
    |walshCoeff (conditional B v t l) (fun i : Fin n => s (t+i))| =
      B.walshProdHT v s t l := by
  induction B generalizing t n l with
  | leaf =>
    rw [TTree.Valid] at hB
    have hn : n = 0 := by omega
    subst n
    cases l <;> simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll,
      walshSign_product,ampBox]
  | coin next ih =>
    rw [TTree.Valid] at hB
    cases l with
    | nil => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
    | cons o l =>
      cases o with
      | inl y =>
        rw [TTree.walshProdHT,coin_coeff,ih y t n (hB y)]
      | inr ys => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
  | cond2 u a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨_, hu, _, _, hn⟩ := hB
    cases l with
    | nil => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
    | cons o l =>
      cases o with
      | inr ys => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
      | inl y =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ n)
        have hb := hn y
        rw [← Nat.add_assoc] at hb
        rw [bits_split, walshCoeff_mul _ (fun x => pHT v a b x y)
          (conditional (next y) v (t+u) l) (cond_split v t a b next y l),
          abs_mul, ih y (t+u) k hb, TTree.walshProdHT]
        rfl
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hu, _, hn⟩ := hB
    cases l with
    | nil => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens,TTree.walshProdHT,conditional,walshCoeff,avgAll]
      | inr ys =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
        have hb := hn ys
        rw [← Nat.add_assoc] at hb
        rw [bits_split, walshCoeff_mul _ (fun x => pHTUnit v U x ys)
          (conditional (next ys) v (t+1) l) (unit_split v t U next ys l),
          abs_mul, ih ys (t+1) k hb, TTree.walshProdHT]
        simp only [Fin.val_eq_zero, Nat.add_zero]
        rfl

theorem factor_start {T : ℕ} (B : TTree) (v : ℝ) (s : Fin T → Bool) (hB : B.IsTTimeTree T)
    (l : List TOut) : |walshCoeff (conditional B v 0 l) s| =
      B.walshProdHT v (extendBits s) 0 l := by
  have hh := factor B v (extendBits s) 0 T (by simpa [TTree.IsTTimeTree] using hB) l
  rw [show (fun i : Fin T => extendBits s (0+i)) = s by ext; simp [extendBits]] at hh
  exact hh
end SqueezeSense.HTLeaf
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

-- HTLeaf
section
open MeasureTheory
namespace SqueezeSense

namespace HTLeaf

/-- For a fixed transcript, the protocol choices are fixed. Continuity in the
input coefficients is enough to integrate this single-transcript density. -/
theorem continuous_dens (B : TTree) (v : ℝ) (t : ℕ) (l : List TOut) :
    Continuous (fun m => B.dens v m t l) := by
  induction B generalizing t l with
  | leaf => cases l <;> exact continuous_const
  | coin next ih =>
    cases l with
    | nil => exact continuous_const
    | cons x l =>
      cases x with
      | inl o => exact continuous_const.mul (ih o t l)
      | inr _ => exact continuous_const
  | cond2 u a b next ih =>
    cases l with
    | nil => exact continuous_const
    | cons x l =>
      cases x with
      | inr _ => exact continuous_const
      | inl o =>
        have hm : Continuous (fun m : ℕ → ℝ =>
            vec2 (∑ j, a j * m (t+j)) (∑ j, b j * m (t+j))) := by
          unfold vec2
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
            (f := fun m : ℕ → ℝ => ![∑ j, a j * m (t+j), ∑ j, b j * m (t+j)]) ?_
          apply continuous_pi
          intro i
          fin_cases i <;> simp <;> fun_prop
        simp only [TTree.dens, g2]
        exact (continuous_const.mul
          ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)).mul (ih o (t+u) l)
  | unit U next ih =>
    cases l with
    | nil => exact continuous_const
    | cons x l =>
      cases x with
      | inl _ => exact continuous_const
      | inr o =>
        exact ((unit_dens_continuous v U o).comp (continuous_apply t)).mul (ih o (t+1) l)

variable {T : ℕ}

private lemma integrable_amp {f : (Fin T → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (ampBox T) := by
  let s : Fin T → Set ℝ := fun _ => Set.Icc (1/2 : ℝ) (3/2)
  have he : ampBox T = (Measure.pi fun _ : Fin T => (volume : Measure ℝ)).restrict
      (Set.univ.pi s) := (Measure.restrict_pi_pi _ _).symm
  rw [he]
  exact ContinuousOn.integrableOn_compact (isCompact_univ_pi (s := s) fun _ => isCompact_Icc)
    hf.continuousOn

lemma coeff_expansion (B : TTree) {v : ℝ} (hv : 0 ≤ v) (p : PMF (Fin T → Bool))
    (l : List TOut) :
    B.leafLaw v (htLaw p) l =
      ENNReal.ofReal (∑ x, (p x).toReal * conditional B v 0 l x) := by
  let f := fun m : Fin T → ℝ => B.dens v (extendBlock m) 0 l
  have hc : Continuous f := by
    apply (continuous_dens B v 0 l).comp (f := extendBlock)
    apply continuous_pi
    intro i
    unfold extendBlock
    by_cases hi : i < T
    · simp only [dif_pos hi]; exact continuous_apply _
    · simp only [dif_neg hi]; exact continuous_const
  have hp (x : Fin T → Bool) (β : Fin T → ℝ) : 0 ≤ f (signedAmp (x,β)) :=
    pwDens_nonneg B hv _ _ _
  have he (x : Fin T → Bool) :
      conditional B v 0 l x = ∫ β, f (signedAmp (x,β)) ∂ampBox T := by
    rfl
  have hn (x : Fin T → Bool) : 0 ≤ conditional B v 0 l x := by
    rw [he]
    exact integral_nonneg (hp x)
  let : IsProbabilityMeasure (ampBox T) := by unfold ampBox; infer_instance
  change (∫⁻ m, ENNReal.ofReal (f m) ∂((p.toMeasure.prod (ampBox T)).map signedAmp)) = _
  rw [lintegral_map hc.measurable.ennreal_ofReal measurable_signedAmp,
    lintegral_prod (fun a => ENNReal.ofReal (f (signedAmp a))) (hc.measurable.ennreal_ofReal.comp measurable_signedAmp).aemeasurable,
    lintegral_fintype, ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      mul_nonneg ENNReal.toReal_nonneg (hn x))]
  apply Finset.sum_congr rfl
  intro x _
  have hi : Integrable (fun β => f (signedAmp (x,β))) (ampBox T) := by
    apply integrable_amp
    apply hc.comp (f := fun β => signedAmp (x,β))
    apply continuous_pi
    intro i
    unfold signedAmp
    fun_prop
  rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _), mul_comm, he,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hp x))]

private lemma ediff_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ediff (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  unfold ediff
  rcases le_total a b with h|h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add,
      ← ENNReal.ofReal_sub _ ha, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero,
      ← ENNReal.ofReal_sub _ hb, abs_of_nonneg (sub_nonneg.mpr h)]

theorem leaf_fourier_bound {k : ℕ} (B : TTree) (hB : B.IsTTimeTree T) {v : ℝ} (hv : 0 ≤ v)
    (p q : PMF (Fin T → Bool)) (h : MatchingMarginals k p q) (l : List TOut) :
    ediff (B.leafLaw v (htLaw p) l) (B.leafLaw v (htLaw q) l) ≤
      ENNReal.ofReal (l1Dist p q *
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool => k < hw s),
          B.walshProdHT v (extendBits s) 0 l) := by
  have hnn (r : PMF (Fin T → Bool)) : 0 ≤ ∑ x, (r x).toReal * conditional B v 0 l x :=
    Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
      (integral_nonneg fun _ => pwDens_nonneg _ hv _ _ _)
  rw [coeff_expansion B hv, coeff_expansion B hv, ediff_real (hnn p) (hnn q)]
  apply ENNReal.ofReal_le_ofReal
  have hh := fourier_bound p q h (conditional B v 0 l)
  simp_rw [fun s => factor_start B v s hB l] at hh
  exact hh

end HTLeaf

theorem ht_leaf : L40 := by
  intro T _ z _ c _ p q hpq B hB l
  exact HTLeaf.leaf_fourier_bound B hB (by unfold vz; positivity) p q hpq l

end SqueezeSense
end

-- FullFactor
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

private lemma full_rebase_unit (U : UTree) (S u t e n : ℝ)
    (h : U.Valid S (u+e) (u+t)) (he : e ≤ n) : U.Valid n e t := by
  induction U generalizing t with
  | leaf => simpa [UTree.Valid] using h
  | coin next ih =>
    rw [UTree.Valid] at h ⊢
    exact fun y => ih y t (h y)
  | exp d a b next ih =>
    rw [UTree.Valid] at h ⊢
    refine ⟨h.1, by linarith [h.2.1], h.2.2.1, Or.inl (by linarith [h.2.1]), fun y => ?_⟩
    apply ih y
    rw [← add_assoc]
    exact h.2.2.2.2 y

private lemma full_rebase_aux (B : TTree) (S : ℝ) (u t T : ℕ)
    (h : B.Valid S (u+T) (u+t)) : B.Valid (T : ℝ) T t := by
  induction B generalizing t with
  | leaf => simpa [TTree.Valid] using h
  | coin next ih =>
    rw [TTree.Valid] at h ⊢
    exact fun y => ih y t (h y)
  | cond2 τ a b next ih =>
    rw [TTree.Valid] at h ⊢
    have ht : t+τ ≤ T := by have := h.2.1; omega
    refine ⟨h.1, ht, h.2.2.1, Or.inl (by exact_mod_cast ht), fun y => ?_⟩
    apply ih y
    rw [← add_assoc]
    exact h.2.2.2.2 y
  | unit U next ih =>
    rw [TTree.Valid] at h ⊢
    have ht : t+1 ≤ T := by have := h.1; omega
    refine ⟨ht, full_rebase_unit U S (u : ℝ) _ _ _ ?_ (by exact_mod_cast ht), fun y => ?_⟩
    · simpa only [add_assoc, Nat.cast_add] using h.2.1
    · apply ih y
      rw [← add_assoc]
      exact h.2.2 y

theorem full_block_rebase {T k : ℕ} {S : ℝ} {B : TTree}
    (hB : B.Valid S ((k+1)*T) (k*T)) : B.IsTTimeTree T := by
  apply full_rebase_aux B S (k*T) 0 T
  simpa only [Nat.add_mul, Nat.one_mul, Nat.add_zero] using hB

private lemma full_proj {T : ℕ} (hT : 1 ≤ T) (ms : ℕ → Fin T → ℝ) (k : ℕ) (j : Fin T) :
    blocksToSeq T ms (k*T+j) = ms k j := by
  simp [blocksToSeq, show 0 < T from hT, Nat.mul_comm k T, Nat.mul_add_div hT,
    Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

private lemma full_proj_block {T : ℕ} (hT : 1 ≤ T) (ms : ℕ → Fin T → ℝ)
    (B : TTree) (v S : ℝ) (k t : ℕ) (hB : B.Valid S (k*T+T) (k*T+t)) (ys : List TOut) :
    B.dens v (blocksToSeq T ms) (k*T+t) ys = B.dens v (extendBlock (ms k)) t ys := by
  have h (i : ℕ) (hi : i < T) : blocksToSeq T ms (k*T+i) = extendBlock (ms k) i := by
    rw [extendBlock, dif_pos hi]
    exact full_proj hT ms k ⟨i,hi⟩
  induction B generalizing t ys with
  | leaf => cases ys <;> rfl
  | coin next ih =>
    cases ys with
    | nil => rfl
    | cons o l =>
      cases o with
      | inr _ => rfl
      | inl y =>
        rw [TTree.Valid] at hB
        rw [TTree.dens, TTree.dens, ih y t (hB y) l]
  | cond2 τ a b next ih =>
    cases ys with
    | nil => rfl
    | cons o l =>
      cases o with
      | inr _ => rfl
      | inl y =>
        rw [TTree.Valid] at hB
        have ht := hB.2.1
        have hp (j : Fin τ) : blocksToSeq T ms (k*T+t+j) = extendBlock (ms k) (t+j) := by
          rw [add_assoc]
          exact h _ (by omega)
        have hnext := hB.2.2.2.2 y
        rw [add_assoc] at hnext
        simp only [TTree.dens, hp, add_assoc (k*T) t τ, ih y (t+τ) hnext l]
  | unit U next ih =>
    cases ys with
    | nil => rfl
    | cons o l =>
      cases o with
      | inl _ => rfl
      | inr z =>
        rw [TTree.Valid] at hB
        have ht := hB.1
        have hnext := hB.2.2 z
        rw [add_assoc] at hnext
        rw [TTree.dens, TTree.dens, h _ (by omega), add_assoc, ih z (t+1) hnext l]

variable {T : ℕ} {α : Type}

private lemma full_gauss_cont {X : Type} [TopologicalSpace X] (a b : X → ℝ)
    (ha : Continuous a) (hb : Continuous b) (v : ℝ) (y : E2) :
    Continuous (fun m => g2 (vec2 (a m) (b m)) v y) := by
  have hm : Continuous (fun m => vec2 (a m) (b m)) := by
    unfold vec2
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun m => ![a m, b m])
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> assumption
  unfold g2
  exact continuous_const.mul ((((continuous_const.sub hm).norm.pow 2).neg.div_const _).rexp)

theorem full_dens_cont (F : FTree T α) (v : ℝ) (k : ℕ) (l : List FOut) :
    Continuous (fun m => F.dens v m k l) := by
  induction F generalizing k l with
  | stop a => cases l <;> exact continuous_const
  | coin next ih =>
    cases l with
    | nil => exact continuous_const
    | cons o l =>
      cases o with
      | inl y => exact continuous_const.mul (ih y k l)
      | inr _ => exact continuous_const
  | block B next ih =>
    cases l with
    | nil => exact continuous_const
    | cons o l =>
      cases o with
      | inl _ => exact continuous_const
      | inr z => exact (HTLeaf.continuous_dens B v (k*T) z).mul (ih z (k+1) l)
  | cond3 τ a b next ih =>
    cases l with
    | nil => exact continuous_const
    | cons o l =>
      cases o with
      | inr _ => exact continuous_const
      | inl y =>
        simp only [FTree.dens]
        exact (full_gauss_cont _ _ (by fun_prop) (by fun_prop) v y).mul (ih y (k+τ) l)

private lemma full_dens_congr (F : FTree T α) (v : ℝ) (k : ℕ) (l : List FOut)
    {m m' : ℕ → ℝ} (h : ∀ j, k*T ≤ j → m j = m' j) :
    F.dens v m k l = F.dens v m' k l := by
  induction F generalizing k l with
  | stop a => cases l <;> rfl
  | coin next ih =>
    cases l with
    | nil => rfl
    | cons o l =>
      cases o with
      | inr _ => rfl
      | inl y => rw [FTree.dens, FTree.dens, ih y k l h]
  | block B next ih =>
    cases l with
    | nil => rfl
    | cons o l =>
      cases o with
      | inl _ => rfl
      | inr z =>
        rw [FTree.dens, FTree.dens, pwDens_congr B v _ _ h, ih z (k+1) l]
        exact fun j hj => h j ((Nat.mul_le_mul_right T (Nat.le_succ k)).trans hj)
  | cond3 τ a b next ih =>
    cases l with
    | nil => rfl
    | cons o l =>
      cases o with
      | inr _ => rfl
      | inl y =>
        have hp (i : Fin τ) (j : Fin T) : m ((k+i)*T+j) = m' ((k+i)*T+j) :=
          h _ ((Nat.mul_le_mul_right T (Nat.le_add_right k i.val)).trans (Nat.le_add_right _ _))
        have hnext := ih y (k+τ) l (fun j hj =>
          h j ((Nat.mul_le_mul_right T (Nat.le_add_right k τ)).trans hj))
        simp only [FTree.dens, hp, hnext]

private lemma full_indep (q : ProbabilityMeasure (Fin T → ℝ)) (k τ : ℕ) :
    IndepFun (fun ms : ℕ → Fin T → ℝ => fun i : Fin τ => ms (k+i))
      (fun ms j => ms (k+τ+j))
      (Measure.infinitePi fun _ : ℕ => (q : Measure (Fin T → ℝ))) := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => (q : Measure (Fin T → ℝ)))
    (X := fun _ x => x) (fun _ => measurable_id)
  apply IndepFun.indepFun_process (Y := fun (j : ℕ) (ms : ℕ → Fin T → ℝ) => ms (k+τ+j))
    (by fun_prop) (fun _ => measurable_pi_apply _)
  intro I
  let A := Finset.Ico k (k+τ)
  let B := I.image (fun j => k+τ+j)
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
    have := (Finset.mem_Ico.mp hi).2
    omega
  let a : Fin τ → A := fun i => ⟨k+i.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  let b : I → B := fun i => ⟨k+τ+i.val, Finset.mem_image.mpr ⟨i.val, i.2, rfl⟩⟩
  exact (h.indepFun_finset A B hd (fun i => measurable_pi_apply i)).comp
    (φ := fun x i => x (a i)) (ψ := fun x i => x (b i)) (by fun_prop) (by fun_prop)

private lemma full_tail_factor (hT : 1 ≤ T) (q : ProbabilityMeasure (Fin T → ℝ))
    (k τ : ℕ) (g : (Fin τ → Fin T → ℝ) → ENNReal) (hg : Measurable g)
    (F : FTree T α) (v : ℝ) (l : List FOut) :
    (∫⁻ ms : ℕ → Fin T → ℝ, g (fun i => ms (k+i)) *
      ENNReal.ofReal (F.dens v (blocksToSeq T ms) (k+τ) l)
      ∂(Measure.infinitePi fun _ : ℕ => (q : Measure (Fin T → ℝ)))) =
    (∫⁻ x, g x ∂(Measure.pi fun _ : Fin τ => (q : Measure (Fin T → ℝ)))) *
      fullLaw F v q (k+τ) l := by
  let P := Measure.infinitePi fun _ : ℕ => (q : Measure (Fin T → ℝ))
  let proj := fun ms : ℕ → Fin T → ℝ => fun i : Fin τ => ms (k+i)
  let tail := fun ms : ℕ → Fin T → ℝ => fun j => ms (k+τ+j)
  let pad := fun ms : ℕ → Fin T → ℝ => fun j => ms (j-(k+τ))
  let f := fun ms => ENNReal.ofReal (F.dens v (blocksToSeq T ms) (k+τ) l)
  have hproj : Measurable proj := by unfold proj; fun_prop
  have htail : Measurable tail := by unfold tail; fun_prop
  have hpad : Measurable pad := by unfold pad; fun_prop
  have hd := (full_dens_cont F v (k+τ) l).measurable.ennreal_ofReal
  have hf : Measurable f := hd.comp (measurable_blocksToSeq T)
  have htail_eq : (f ∘ pad) ∘ tail = f := by
    funext ms
    apply congrArg ENNReal.ofReal
    apply full_dens_congr
    intro i hi
    have hdiv := (Nat.le_div_iff_mul_le hT).mpr hi
    simp only [blocksToSeq, dif_pos (show 0 < T from hT), pad, tail, Nat.add_sub_of_le hdiv]
  have hi : IndepFun (g ∘ proj) f P := by
    have h := (full_indep q k τ).comp hg (hf.comp hpad)
    change IndepFun (g ∘ proj) ((f ∘ pad) ∘ tail) P at h
    rwa [htail_eq] at h
  have hmap : P.map proj = Measure.pi fun _ : Fin τ => (q : Measure (Fin T → ℝ)) := by
    unfold P proj
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin τ => k+i.val)
      (by intro i j e; exact Fin.ext (Nat.add_left_cancel e)), Measure.infinitePi_eq_pi]
  rw [fullLaw, blockSignal, lintegral_map hd (measurable_blocksToSeq T), ← hmap,
    lintegral_map hg hproj]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hg.comp hproj) hf hi

theorem fullLaw_block {S : ℝ} (hT : 1 ≤ T) (B : TTree) (N : List TOut → FTree T α)
    (v : ℝ) (hv : 0 ≤ v) (q : ProbabilityMeasure (Fin T → ℝ)) (k : ℕ)
    (hB : B.Valid S ((k+1)*T) (k*T)) (ys : List TOut) (l : List FOut) :
    fullLaw (.block B N) v q k (.inr ys :: l) =
      B.leafLaw v q ys * fullLaw (N ys) v q (k+1) l := by
  let f := fun x : Fin T → ℝ => ENNReal.ofReal (B.dens v (extendBlock x) 0 ys)
  have hf : Measurable f := by
    apply (HTLeaf.continuous_dens B v 0 ys).measurable.ennreal_ofReal.comp (f := extendBlock)
    apply measurable_pi_lambda
    intro i
    unfold extendBlock
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have he := measurePreserving_eval (fun _ : Fin 1 => (q : Measure (Fin T → ℝ))) 0
  have hleaf : B.leafLaw v q ys =
      ∫⁻ x, (f ∘ Function.eval (0 : Fin 1)) x
        ∂Measure.pi (fun _ : Fin 1 => (q : Measure (Fin T → ℝ))) := by
    change (∫⁻ x, f x ∂(q : Measure (Fin T → ℝ))) = _
    exact (congrArg (fun μ => ∫⁻ x, f x ∂μ) he.map_eq.symm).trans
      (lintegral_map hf he.measurable)
  rw [hleaf, ← full_tail_factor hT q k 1 _ (hf.comp he.measurable) (N ys) v l]
  rw [fullLaw, blockSignal, lintegral_map
    (full_dens_cont (.block B N) v k (.inr ys :: l)).measurable.ennreal_ofReal
    (measurable_blocksToSeq T)]
  refine lintegral_congr fun ms => ?_
  have hB' : B.Valid S (k*T+T) (k*T+0) := by
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_zero] using hB
  rw [FTree.dens, ENNReal.ofReal_mul (pwDens_nonneg B hv _ _ _)]
  exact congrArg₂ (· * ·) (congrArg ENNReal.ofReal (full_proj_block hT ms B v S k 0 hB' ys)) rfl

theorem fullLaw_cond3 (hT : 1 ≤ T) (τ : ℕ) (a b : Fin τ → Fin T → ℝ)
    (N : E2 → FTree T α) (v : ℝ) (hv : 0 ≤ v) (q : ProbabilityMeasure (Fin T → ℝ))
    (k : ℕ) (y : E2) (l : List FOut) :
    fullLaw (.cond3 τ a b N) v q k (.inl y :: l) =
      (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) v y)
        ∂(Measure.pi fun _ : Fin τ => (q : Measure (Fin T → ℝ)))) *
      fullLaw (N y) v q (k+τ) l := by
  let d := fun (a : Fin τ → Fin T → ℝ) (ms : Fin τ → Fin T → ℝ) => ∑ i, a i ⬝ᵥ ms i
  have hd (c : Fin τ → Fin T → ℝ) : Continuous (d c) := by
    unfold d dotProduct
    fun_prop
  have hg := (full_gauss_cont (d a) (d b) (hd a) (hd b) v y).measurable.ennreal_ofReal
  rw [← full_tail_factor hT q k τ _ hg (N y) v l, fullLaw, blockSignal,
    lintegral_map (full_dens_cont (.cond3 τ a b N) v k (.inl y :: l)).measurable.ennreal_ofReal
      (measurable_blocksToSeq T)]
  refine lintegral_congr fun ms => ?_
  simp only [FTree.dens, full_proj hT]
  rw [ENNReal.ofReal_mul (by unfold g2; positivity)]
  rfl

end SqueezeSense
end

-- GameTree
section
namespace SqueezeSense
open MeasureTheory

private lemma coin_budget {T : ℕ} (C : ℝ) :
    RowBudget (T := T) intE2 (fun _ y => ENNReal.ofReal (coinDens y)) 0 C := by
  intro a b _ hb
  have hf : (∑ s, b s) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun s _ => hb s)
  simp only [ediff, tsub_self, add_zero, Finset.sum_const_zero, mul_zero, zero_add,
    Nat.cast_zero, ← Finset.sum_mul, lower_intE2.const_mul _ _ hf, coin_total, mul_one, le_refl]

private lemma coin_law {T : ℕ} {α : Type} (N : E2 → FTree T α) (v : ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (k : ℕ) (y : E2) (l : List FOut) :
    fullLaw (.coin N) v q k (.inl y :: l) =
      ENNReal.ofReal (coinDens y) * fullLaw (N y) v q k l := by
  have h : 0 ≤ coinDens y := by unfold coinDens; split <;> norm_num
  simp only [fullLaw, FTree.dens, ENNReal.ofReal_mul h,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Carry arbitrary likelihood weights through the tree. Each observation
updates both weights before the continuation bound is applied. -/
private theorem game_weighted (h27 : L27) (step : GameStep) {T : ℕ} (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : BlockBudget z q C) (n k : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n k)
    (a : ENNReal) (b : (Fin T → Bool) → ENNReal) :
    fInt (fun l => ∑ s ∈ nonzeroStrs T,
      2 * max (a * fullLaw F (vz z) (q (zeroStr T)) k l)
        (b s * fullLaw F (vz z) (q s) k l)) ≤
    (∑ s ∈ nonzeroStrs T, 2 * max a (b s)) +
      a * (2 * (nonzeroStrs T).card * ENNReal.ofReal C) * ((n-k : ℕ) : ENNReal) := by
  have hv : 0 ≤ vz z := by unfold vz; positivity
  induction F generalizing k a b with
  | stop x =>
    rw [FTree.Valid] at hF
    have hm (q' : ProbabilityMeasure (Fin T → ℝ)) : blockSignal T q' Set.univ = 1 := by
      rw [blockSignal, Measure.map_apply (measurable_blocksToSeq T) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    refine (fInt_cons_le _).trans ?_
    simp [fullLaw, FTree.dens, hm, lower_fInt.zero, lower_tInt.zero, lower_intE2.zero, hF]
  | coin N ih =>
    rw [FTree.Valid] at hF
    have hem (q') : fullLaw (.coin N) (vz z) q' k [] = 0 := by simp [fullLaw, FTree.dens]
    have hno (q' y l) : fullLaw (.coin N) (vz z) q' k (.inr y :: l) = 0 := by
      simp [fullLaw, FTree.dens]
    refine (fInt_cons_le _).trans ?_
    simp only [hem, hno, coin_law, mul_zero, max_self, Finset.sum_const_zero,
      lower_fInt.zero, lower_tInt.zero, add_zero, zero_add]
    have hs := step hT lower_intE2 (coin_budget (T := T) C) a b (n-k)
    rw [Nat.zero_add] at hs
    refine le_trans (lower_intE2.mono fun y => ?_) hs
    simpa only [mul_assoc] using ih y k (hF y) (a * ENNReal.ofReal (coinDens y))
      (fun s => b s * ENNReal.ofReal (coinDens y))
  | cond3 τ u w N ih =>
    rw [FTree.Valid] at hF
    obtain ⟨hτ, hle, huw, _, hn⟩ := hF
    have hem (q') : fullLaw (.cond3 τ u w N) (vz z) q' k [] = 0 := by
      simp [fullLaw, FTree.dens]
    have hno (q' y l) : fullLaw (.cond3 τ u w N) (vz z) q' k (.inr y :: l) = 0 := by
      simp [fullLaw, FTree.dens]
    refine (fInt_cons_le _).trans ?_
    simp only [hem, hno, fullLaw_cond3 hT τ u w N _ hv, mul_zero, max_self,
      Finset.sum_const_zero, lower_fInt.zero, lower_tInt.zero, add_zero, zero_add]
    have hs := step hT lower_intE2 (cond_budget h27 hT z hz q C hB τ hτ u w huw)
      a b (n - (k + τ))
    rw [show τ + (n - (k + τ)) = n-k by omega] at hs
    refine le_trans (lower_intE2.mono fun y => ?_) hs
    simp only [← mul_assoc _ _ (fullLaw _ _ _ _ _)]
    exact ih y (k+τ) (hn y) _ _
  | block B N ih =>
    rw [FTree.Valid] at hF
    obtain ⟨hle, hb, hn⟩ := hF
    have hem (q') : fullLaw (.block B N) (vz z) q' k [] = 0 := by simp [fullLaw, FTree.dens]
    have hno (q' y l) : fullLaw (.block B N) (vz z) q' k (.inl y :: l) = 0 := by
      simp [fullLaw, FTree.dens]
    refine (fInt_cons_le _).trans ?_
    simp only [hem, hno, fullLaw_block hT B N _ hv _ _ hb, mul_zero, max_self,
      Finset.sum_const_zero, lower_fInt.zero, lower_intE2.zero, zero_add]
    have hr : RowBudget tInt (fun s => B.leafLaw (vz z) (q s)) 1 C := by
      intro x d hx hd
      simpa only [Nat.cast_one, mul_one] using hB B (full_block_rebase hb) x d hx hd
    have hs := step hT lower_tInt hr a b (n - (k + 1))
    rw [show 1 + (n - (k + 1)) = n-k by omega] at hs
    refine le_trans (lower_tInt.mono fun y => ?_) hs
    simpa only [mul_assoc] using ih y (k+1) (hn y) (a * B.leafLaw (vz z) (q (zeroStr T)) y)
      (fun s => b s * B.leafLaw (vz z) (q s) y)

theorem game_bound (h27 : L27) (step : GameStep) {T : ℕ} (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hB : BlockBudget z q C) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0) :
    GameBound z q C n F := by
  have h := game_weighted h27 step hT z hz q C hB n 0 F hF 1 (fun _ => 1)
  unfold GameBound
  simpa only [FTree.leafLaw, fullLaw, one_mul, max_self, mul_one, Finset.sum_const, nsmul_eq_mul,
    Nat.sub_zero, mul_comm ((nonzeroStrs T).card : ENNReal) 2] using h

end SqueezeSense
end

-- GameStepProof
section
namespace SqueezeSense

private theorem game_max_le (a b x y : ENNReal) :
    2 * max (a*x) (b*y) ≤ a * ediff y x + (a*x + (a+2*(b-a))*y) := by
  have hxy : x ≤ y + ediff y x :=
    le_add_tsub.trans (add_le_add le_rfl le_add_self)
  have hyx : y ≤ x + ediff y x :=
    le_add_tsub.trans (add_le_add le_rfl le_self_add)
  rw [mul_max_of_nonneg _ _ (zero_le)]
  apply max_le
  · calc
      2 * (a*x) = a*x + a*x := by ring
      _ ≤ a*x + a*(y + ediff y x) := add_le_add le_rfl (mul_le_mul_right hxy _)
      _ = a * ediff y x + (a*x + a*y) := by ring
      _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_left le_self_add _))
  · calc
      2 * (b*y) ≤ 2 * ((a + (b-a))*y) :=
        mul_le_mul_right (mul_le_mul_left le_add_tsub _) _
      _ = a*y + (a+2*(b-a))*y := by ring
      _ ≤ a*(x + ediff y x) + (a+2*(b-a))*y :=
        add_le_add (mul_le_mul_right hyx _) le_rfl
      _ = _ := by ring

private theorem game_split {T : ℕ} (f : (Fin T → Bool) → ENNReal) :
    ∑ s, f s = f (zeroStr T) + ∑ s ∈ nonzeroStrs T, f s := by
  rw [nonzeroStrs, Finset.filter_ne', Finset.add_sum_erase _ _ (Finset.mem_univ _)]

theorem game_step : GameStep := by
  intro T hT X I hI P τ C hP a b r
  let Z := zeroStr T
  let S := nonzeroStrs T
  let E : ENNReal := 2 * S.card * ENNReal.ofReal C
  by_cases ht : (∑ s ∈ S, 2 * max a (b s)) = ⊤
  · change _ ≤ (∑ s ∈ S, 2 * max a (b s)) + _
    rw [ht, top_add]
    exact le_top
  have hf (s) (hs : s ∈ S) : max a (b s) ≠ ⊤ := by
    have hu : 2 * max a (b s) ≤ ∑ i ∈ S, 2 * max a (b i) :=
      Finset.single_le_sum (f := fun i => 2 * max a (b i)) (fun i _ => zero_le) hs
    intro he
    rw [he, ENNReal.mul_top (by norm_num)] at hu
    exact ht (top_unique hu)
  have hmem (s) (hs : s ∈ S) : s ≠ Z := (Finset.mem_filter.mp hs).2
  have hne : (fun _ : Fin T => true) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    have hh : true = false := congrFun h ⟨0,hT⟩; contradiction
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top (hf _ hne) (le_max_left _ _)
  let w := fun s => a + 2 * (b s - a)
  let d := fun s => if s = Z then a * S.card + a * E * r else w s
  have hd (s) : d s ≠ ⊤ := by
    unfold d
    split
    · have hE : E ≠ ⊤ := by unfold E; finiteness
      finiteness
    · rename_i hs
      have hbs := ne_top_of_le_ne_top (hf s (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hs⟩)) (le_max_right a (b s))
      exact ENNReal.add_ne_top.mpr ⟨ha, ENNReal.mul_ne_top (by norm_num)
        (ENNReal.sub_ne_top hbs)⟩
  have hd0 : d (zeroStr T) = a * S.card + a * E * r := if_pos rfl
  have hd1 (s) (hs : s ∈ nonzeroStrs T) : d s = w s := if_neg (hmem _ hs)
  refine le_trans (hI.mono ?_) ((hP a d ha hd).trans ?_)
  · intro y
    have h := Finset.sum_le_sum (s := nonzeroStrs T)
      (fun s _ => game_max_le a (b s) (P (zeroStr T) y) (P s y))
    refine (add_le_add h le_rfl).trans ?_
    rw [game_split (fun s => d s * P s y), hd0,
      Finset.sum_congr rfl (show ∀ s ∈ nonzeroStrs T, d s * P s y = w s * P s y by
        intro s hs; rw [hd1 s hs])]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    simp only [S, E, w]
    exact le_of_eq (by ring)
  · have hm (s) : 2 * max a (b s) = a + w s := by
      rw [← add_tsub_eq_max]
      unfold w
      ring
    rw [game_split d, hd0, Finset.sum_congr rfl hd1]
    simp only [hm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_add, E, S]
    exact le_of_eq (by ring)
end SqueezeSense
end

-- GameConclusion
section
namespace SqueezeSense
open MeasureTheory

private lemma guess_bound {T : ℕ} (z : ℝ)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (F : FTree T ((Fin T → Bool) → Bool)) (s : Fin T → Bool) :
    4 * ((1 / 2 : ENNReal) *
      (F.succProb (vz z) (q (zeroStr T)) (fun a => !(a s)) +
       F.succProb (vz z) (q s) (fun a => a s))) ≤
    fInt (fun l => 2 * max (F.leafLaw (vz z) (q (zeroStr T)) l)
      (F.leafLaw (vz z) (q s) l)) := by
  have h4 : (4:ENNReal) * (1/2) = 2 := by
    rw [show (4:ENNReal) = 2*2 by norm_num, mul_assoc, one_div,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
  rw [← mul_assoc, h4, lower_fInt.const_mul 2 _ (by simp)]
  apply mul_le_mul_right
  unfold FTree.succProb
  refine (lower_fInt.add_le _ _).trans (lower_fInt.mono ?_)
  intro l
  unfold FTree.ansInd
  cases F.ans l with
  | none => simp
  | some a => cases hs : a s <;> simp [hs]

/-- The success criterion forces the sum of the pointwise larger of the two
leaf densities to be large. Lower-integral superadditivity suffices throughout. -/
theorem game_conclusion {T : ℕ} (hT : 1 ≤ T) (z : ℝ)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hC : 0 < C) (n : ℕ) (F : FTree T ((Fin T → Bool) → Bool))
    (hg : GameBound z q C n F) (hsucc : (2 / 3 : ENNReal) ≤ succ26 (vz z) F q) :
    1 / (3 * C) ≤ n := by
  let S := nonzeroStrs T
  have hcard : S.card = 2^T - 1 := by
    unfold S
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hn : 0 < S.card := by
    rw [hcard]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by norm_num) (show T ≠ 0 by omega))
  have he : (S.card : ENNReal) = (2:ENNReal)^T-1 := by rw [hcard, ENNReal.natCast_sub]; simp
  unfold succ26 avgNonzero at hsucc
  rw [← he] at hsucc
  have h := mul_le_mul_right ((ENNReal.le_div_iff_mul_le
    (Or.inl (by positivity)) (Or.inl (by simp))).mp hsucc) 4
  rw [Finset.mul_sum] at h
  have hup : (4:ENNReal) * (2/3 * S.card) ≤ 2 * S.card + 2 * S.card * ENNReal.ofReal C * n := by
    refine h.trans ((Finset.sum_le_sum (fun s _ => guess_bound z q F s)).trans ?_)
    exact (lower_fInt.sum_le S (fun s l => 2 * max (F.leafLaw (vz z) (q (zeroStr T)) l)
      (F.leafLaw (vz z) (q s) l))).trans hg
  have hr := ENNReal.toReal_mono (by finiteness) hup
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hC.le] at hr
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < S.card by positivity)
  linarith only [hr]

end SqueezeSense
end

-- BlockSolves
section
namespace SqueezeSense
open MeasureTheory

/-- A weighted single-block estimate controls the success of any adaptive tree. -/
theorem block_solves (h27 : L27) {T : ℕ} (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ))
    (C : ℝ) (hC : 0 < C) (hB : BlockBudget z q C) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (hsucc : (2 / 3 : ENNReal) ≤ succ26 (vz z) F q) : 1 / (3 * C) ≤ n :=
  game_conclusion hT z q C hC n F (game_bound h27 game_step hT z hz q C hB n F hF) hsucc

end SqueezeSense
end

-- TreeShift
section
namespace SqueezeSense

private theorem shift_U_aux {S t r : ℝ} {U : UTree} (h : U.Valid S (t + 1) r) :
    U.Valid 1 1 (r - t) := by
  induction U generalizing r with
  | leaf =>
    rw [UTree.Valid] at h ⊢
    linarith
  | coin next ih =>
    rw [UTree.Valid] at h ⊢
    exact fun y => ih y (h y)
  | exp d a b next ih =>
    rw [UTree.Valid] at h ⊢
    obtain ⟨hd, he, hs, _, hnext⟩ := h
    refine ⟨hd, by linarith, hs, Or.inl (by linarith), fun y => ?_⟩
    rw [show r - t + d = r + d - t by ring]
    exact ih y (hnext y)

/-- Rebase an embedded unit-time subtree to the interval [0, 1]. -/
theorem unit_shift_valid {S : ℝ} {t : ℕ} {U : UTree}
    (hU : U.Valid S ((t+1:ℕ):ℝ) (t:ℝ)) : U.Valid 1 1 0 := by
  rw [Nat.cast_add, Nat.cast_one] at hU
  simpa using shift_U_aux hU

end SqueezeSense
end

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

-- Heavy
section
namespace SqueezeSense

theorem heavy_card (T c : ℕ) (hc : 1 ≤ c ∧ c ≤ T) :
    (Finset.univ.filter (fun s : Fin T → Bool => T - c < hw s)).card =
      ∑ r ∈ Finset.range c, T.choose r := by
  let f (s : Fin T → Bool) := Finset.univ.filter fun i => ¬ s i = true
  let g (S : Finset (Fin T)) := fun i => decide (i ∉ S)
  have hgf (s : Fin T → Bool) : g (f s) = s := by
    funext i
    simp [g,f]
  have hfg (S : Finset (Fin T)) : f (g S) = S := by
    ext i
    simp [g,f]
  have hfilter : (Finset.univ.filter (fun s : Fin T → Bool => T - c < hw s)) =
      Finset.univ.filter (fun s => (f s).card ∈ Finset.range c) := by
    ext s
    have hs : hw s + (f s).card = T := by
      simpa only [hw, f, Finset.card_univ, Fintype.card_fin] using!
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => s i = true)
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and]
    omega
  rw [hfilter, ← Finset.sum_card_fiberwise_eq_card_filter _ _ (fun s => (f s).card)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcard : ((Finset.univ : Finset (Fin T)).powersetCard r).card = T.choose r := by simp
  rw [← hcard]
  refine Finset.card_bij' (fun s _ => f s) (fun S _ => g S) ?_ ?_ (fun s _ => hgf s)
    (fun S _ => hfg S)
  · intro s hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hs).2⟩
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfg]; exact (Finset.mem_powersetCard.mp hS).2⟩

noncomputable def htCount {T : ℕ} (s : Fin T → Bool) (t : ℕ) : ℕ :=
  hw (fun i : Fin (T - t) => extendBits s (t+i))

theorem htCount_start {T : ℕ} (s : Fin T → Bool) : htCount s 0 = hw s := by
  simp [htCount, extendBits]

theorem htCount_end {T : ℕ} (s : Fin T → Bool) : htCount s T = 0 := by
  simp [htCount, hw]
  intro x
  have hx := x.isLt
  omega

private lemma hw_sum_range (n : ℕ) (u : ℕ → Bool) :
    hw (fun i : Fin n => u i) = ∑ i ∈ Finset.range n, if u i then 1 else 0 := by
  rw [hw, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if u i then 1 else 0) n

theorem htCount_split {T : ℕ} (s : Fin T → Bool) (t u : ℕ) (htu : t+u ≤ T) :
    htCount s t = hw (fun i : Fin u => extendBits s (t+i)) + htCount s (t+u) := by
  unfold htCount
  rw [hw_sum_range (T-t) (fun i => extendBits s (t+i)),
    hw_sum_range u (fun i => extendBits s (t+i)),
    hw_sum_range (T-(t+u)) (fun i => extendBits s (t+u+i)),
    show T-t = u + (T-(t+u)) by omega, Finset.sum_range_add]
  simp [add_assoc]

end SqueezeSense
end

-- TestingTree
section
open MeasureTheory ProbabilityTheory

namespace SqueezeSense
namespace TestingTree

theorem meas_pHT (v : ℝ) {d : ℕ} (a b : Fin d → ℝ) (ξ : Fin d → Bool) :
    Measurable (pHT v a b ξ) := by
  let f := fun y : E2 => fun β : Fin d → ℝ =>
    g2 (vec2 (∑ j, sgn (ξ j) * β j * a j) (∑ j, sgn (ξ j) * β j * b j)) v y
  have hm : Continuous f.uncurry := by
    have hv : Continuous fun x : ℝ × ℝ => vec2 x.1 x.2 := by
      unfold vec2
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        (f := fun x : ℝ × ℝ => ![x.1, x.2])
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    have h' : Continuous fun u : E2 × (Fin d → ℝ) =>
        vec2 (∑ j, sgn (ξ j) * u.2 j * a j) (∑ j, sgn (ξ j) * u.2 j * b j) :=
      hv.comp (f := fun u : E2 × (Fin d → ℝ) => (∑ j, sgn (ξ j) * u.2 j * a j,
        ∑ j, sgn (ξ j) * u.2 j * b j)) (by fun_prop)
    dsimp only [Function.uncurry, f, g2]
    fun_prop

  exact (hm.stronglyMeasurable.integral_prod_right (ν := Measure.pi fun _ : Fin d =>
    (ampLaw : Measure ℝ))).measurable

theorem meas_walsh (v : ℝ) {d : ℕ} (a b : Fin d → ℝ) (σ : Fin d → Bool) :
    Measurable (walsh (pHT v a b) σ) := by
  unfold walsh avgAll
  have hf := meas_pHT v a b
  fun_prop

variable {ι : Type}

theorem measurable_row (S : Finset ι) (f : ι → E2 → ℝ) (M : ι → ℝ)
    (h : ∀ i y, 0 ≤ f i y) (hm : ∀ i, Measurable (f i))
    (hb : ∀ i, intE2 (fun x => ENNReal.ofReal (f i x)) ≤ ENNReal.ofReal (M i))
    (hM : ∀ i, 0 ≤ M i) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    intE2 (fun y => ENNReal.ofReal (∑ i ∈ S, w i * f i y)) ≤
      ENNReal.ofReal (∑ i ∈ S, w i * M i) := by
  unfold intE2
  simp_rw [fun y => ENNReal.ofReal_sum_of_nonneg (s := S)
    (f := fun i => w i * f i y) (fun i _ => mul_nonneg (hw i) (h i y))]
  rw [lintegral_finsetSum S (f := fun i x => ENNReal.ofReal (w i * f i x))
    (fun i _ => (measurable_const.mul (hm i)).ennreal_ofReal),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (hM i))]
  apply Finset.sum_le_sum
  intro i _
  simp only [ENNReal.ofReal_mul (hw i), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hb i) _

private theorem weighted_row (h : HTWeightedUnit) (z : ℝ) (hz : 1 ≤ z)
    (U : UTree) (hU : U.Valid 1 1 0) (S : Finset ι) (b : ι → Bool)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    uInt (fun y => ENNReal.ofReal
      (∑ i ∈ S, w i * |walsh (pHTUnit (vz z) U) (fun _ => b i) y|)) ≤
    ENNReal.ofReal (∑ i ∈ S, w i * Real.exp (-gammaZ z * SqueezeSense.hw (fun _ : Fin 1 => b i))) := by
  let A := ∑ i ∈ S, if b i = false then w i else 0
  let B := ∑ i ∈ S, if b i = true then w i else 0
  have ha : 0 ≤ A := Finset.sum_nonneg fun i _ => by split <;> simp [hw]
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => by split <;> simp [hw]
  have he (g : Bool → ℝ) : (∑ i ∈ S, w i * g (b i)) = A * g false + B * g true := by
    unfold A B
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hi : b i <;> simp
  have he' (y : List E2) := he (fun u => |walsh (pHTUnit (vz z) U) (fun _ => u) y|)
  simp_rw [he']
  rw [he (fun u => Real.exp (-gammaZ z * SqueezeSense.hw (fun _ : Fin 1 => u)))]
  simpa [SqueezeSense.hw] using h z hz U hU A B ha hb

private theorem reweight {X : Type} {I : (X → ENNReal) → ENNReal} (hI : Lower I)
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ι → X → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (M m C : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (he : ∀ i, M i = m i * C i)
    (h : ∀ W : ι → ℝ, (∀ i, 0 ≤ W i) →
      I (fun x => ENNReal.ofReal (∑ i ∈ S, W i * f i x)) ≤ ENNReal.ofReal (∑ i ∈ S, W i * C i))
    (g : X → ι → List TOut → ℝ)
    (hg : ∀ x (W : ι → ℝ), (∀ i, 0 ≤ W i) →
      tInt (fun l => ENNReal.ofReal (∑ i ∈ S, W i * g x i l)) ≤ ENNReal.ofReal (∑ i ∈ S, W i * m i)) :
    I (fun x => tInt fun l => ENNReal.ofReal (∑ i ∈ S, w i * (f i x * g x i l))) ≤
      ENNReal.ofReal (∑ i ∈ S, w i * M i) := by
  simp_rw [he, ← mul_assoc]
  refine le_trans ?_ (h (fun i => w i * m i) (fun i => mul_nonneg (hw i) (hm i)))
  apply hI.mono
  intro x
  simp_rw [mul_right_comm (w _) (m _)]
  exact hg x (fun i => w i * f i x) (fun i => mul_nonneg (hw i) (hf i x))

theorem decay_split {T : ℕ} (s : Fin T → Bool) (z : ℝ) (t u : ℕ) (htu : t+u ≤ T) :
    Real.exp (-gammaZ z * htCount s t) = Real.exp (-gammaZ z * htCount s (t+u)) *
      Real.exp (-gammaZ z * hw (fun i : Fin u => extendBits s (t+i))) := by
  rw [htCount_split s t u htu, Nat.cast_add, mul_add, Real.exp_add, mul_comm]

theorem measurable_coinDens : Measurable coinDens := by
  have hm (i : Fin 2) : Measurable fun y : E2 => y i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable
  unfold coinDens
  exact Measurable.ite ((measurableSet_le measurable_const (hm 0)).inter
    ((measurableSet_le (hm 0) measurable_const).inter
      ((measurableSet_le measurable_const (hm 1)).inter
        (measurableSet_le (hm 1) measurable_const)))) measurable_const measurable_const

/-- Keep the finite sum inside the lower integrals throughout the induction.
Every observation reweights the surviving Walsh terms by the observed factor. -/
private theorem weighted_tree (h46 : L46) (hweighted : HTWeightedUnit) (z : ℝ) (hz : 1 ≤ z)
    (T t : ℕ) (S : Finset (Fin T → Bool)) (B : TTree) (hB : B.Valid T T t)
    (w : (Fin T → Bool) → ℝ) (hw' : ∀ i, 0 ≤ w i) :
    tInt (fun l => ENNReal.ofReal (∑ i ∈ S, w i * B.walshProdHT (vz z) (extendBits i) t l)) ≤
      ENNReal.ofReal (∑ i ∈ S, w i * Real.exp (-gammaZ z * htCount i t)) := by
  obtain ⟨_, hC, hcoin⟩ := h46 z hz
  induction B generalizing t w with
  | leaf =>
    rw [TTree.Valid] at hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.walshProdHT, mul_zero, mul_one, Finset.sum_const_zero, ENNReal.ofReal_zero,
      lower_tInt.zero, lower_intE2.zero, lower_uInt.zero, add_zero, hB, htCount_end,
      Nat.cast_zero, Real.exp_zero, le_refl]
  | coin next ih =>
    rw [TTree.Valid] at hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.walshProdHT, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero,
      lower_tInt.zero, lower_uInt.zero, zero_add, add_zero]
    have hpos (y : E2) : 0 ≤ coinDens y := by unfold coinDens; split <;> norm_num
    exact reweight lower_intE2 S w hw' (fun _ => coinDens) (fun _ => hpos)
      (fun i => Real.exp (-gammaZ z * htCount i t))
      (fun i => Real.exp (-gammaZ z * htCount i t)) (fun _ => 1)
      (fun _ => (Real.exp_pos _).le) (fun _ => (mul_one _).symm)
      (measurable_row S _ _ (fun _ => hpos) (fun _ => measurable_coinDens)
        (fun _ => by simpa using hcoin) (fun _ => zero_le_one))
      (fun y i => (next y).walshProdHT (vz z) (extendBits i) t)
      (fun y W hW => ih y t (hB y) W hW)
  | cond2 τ a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hτ, hle, hab, _, hn⟩ := hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.walshProdHT, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero,
      lower_tInt.zero, lower_uInt.zero, zero_add, add_zero]
    exact reweight lower_intE2 S w hw'
      (fun i y => |walsh (pHT (vz z) a b) (fun j => extendBits i (t+j)) y|)
      (fun _ _ => abs_nonneg _) (fun i => Real.exp (-gammaZ z * htCount i t))
      (fun i => Real.exp (-gammaZ z * htCount i (t+τ)))
      (fun i => Real.exp (-gammaZ z * hw (fun j : Fin τ => extendBits i (t+j))))
      (fun _ => (Real.exp_pos _).le) (fun i => decay_split i z t τ hle)
      (measurable_row S _ _ (fun _ _ => abs_nonneg _)
        (fun i => (meas_walsh (vz z) a b (fun j => extendBits i (t+j))).abs)
        (fun i => by
          simpa only [intE2, eLpNorm_one_eq_lintegral_enorm, Real.enorm_eq_ofReal_abs] using
            hC τ hτ a b hab (fun j => extendBits i (t+j))) (fun _ => (Real.exp_pos _).le))
      (fun y i => (next y).walshProdHT (vz z) (extendBits i) (t+τ))
      (fun y W hW => ih y (t+τ) (hn y) W hW)
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hle, hu, hn⟩ := hB
    refine (tInt_cons_le _).trans ?_
    simp only [TTree.walshProdHT, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero,
      lower_tInt.zero, lower_intE2.zero, zero_add]
    exact reweight lower_uInt S w hw'
      (fun i y => |walsh (pHTUnit (vz z) U) (fun _ => extendBits i t) y|)
      (fun _ _ => abs_nonneg _) (fun i => Real.exp (-gammaZ z * htCount i t))
      (fun i => Real.exp (-gammaZ z * htCount i (t+1)))
      (fun i => Real.exp (-gammaZ z * hw (fun _ : Fin 1 => extendBits i t)))
      (fun _ => (Real.exp_pos _).le)
      (fun i => by simpa only [Fin.val_eq_zero, Nat.add_zero] using decay_split i z t 1 hle)
      (weighted_row hweighted z hz U (unit_shift_valid hu) S (fun i => extendBits i t))
      (fun y i => (next y).walshProdHT (vz z) (extendBits i) (t+1))
      (fun y W hW => ih y (t+1) (hn y) W hW)

end TestingTree

open TestingTree

theorem of_tree_testing (h40 : L40) (h46 : L46) (hweighted : HTWeightedUnit) : L47 := by
  intro T hT z hz c hc p q hpq B hB
  let S := Finset.univ.filter (fun s : Fin T → Bool => T - c < hw s)
  have hd : 0 ≤ l1Dist p q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb := weighted_tree h46 hweighted z hz T 0 S B hB (fun _ => l1Dist p q) (fun _ => hd)
  have hg : 0 ≤ gammaZ z := by unfold gammaZ; positivity
  refine le_trans (mul_le_mul_right ((lower_tInt.mono ?_).trans hb) _) ?_
  · intro l
    simpa only [S, Finset.mul_sum] using h40 T hT z hz c hc p q hpq B hB l
  rw [show (1/2 : ENNReal) = ENNReal.ofReal (1/2) by norm_num [ENNReal.ofReal_div_of_pos],
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply ENNReal.ofReal_mono
  calc
    _ ≤ (1/2 : ℝ) * ∑ _s ∈ S, l1Dist p q * Real.exp (-gammaZ z * ((T : ℝ) - c + 1)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)
      intro s hs
      rw [htCount_start]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hd
      refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hg)
      rw [← Nat.cast_sub hc.2]
      exact_mod_cast (show T - c + 1 ≤ hw s from (Finset.mem_filter.mp hs).2)
    _ = _ := by
      unfold S
      rw [Finset.sum_const, nsmul_eq_mul, heavy_card T c hc, Nat.cast_sum]
      ring

end SqueezeSense
end

-- HTMixed
section
namespace SqueezeSense.HTMixed
open MeasureTheory HTLeaf TestingTree

def PlusUnit : Prop := ∀ (z : ℝ) (_hz : 1 ≤ z) (U : UTree) (_hU : U.Valid 1 1 0)
    (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    uInt (fun ys => ENNReal.ofReal
      (a * |walsh (pHTUnit (vz z) U) (fun _ => false) ys| +
       b * |walsh (pHTUnit (vz z) U) (fun _ => true) ys| +
       c * pHTUnit (vz z) U (fun _ => false) ys +
       d * pHTUnit (vz z) U (fun _ => true) ys)) ≤
      ENNReal.ofReal (a + b * Real.exp (-gammaZ z) + c + d)

theorem gaussian_mass {u : ℕ} (z : ℝ) (hz : 1 ≤ z) (a b : Fin u → ℝ) (x : Fin u → Bool) :
    intE2 (fun y => ENNReal.ofReal (pHT (vz z) a b x y)) ≤ ENNReal.ofReal 1 := by
  have hv : 0 < vz z := by
    have : 0 < z := by linarith
    unfold vz
    positivity
  let m := fun β : Fin u → ℝ =>
    vec2 (∑ j, sgn (x j) * β j * a j) (∑ j, sgn (x j) * β j * b j)
  have hm : Continuous m := by
    unfold m vec2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun β : Fin u → ℝ =>
        ![∑ j, sgn (x j) * β j * a j, ∑ j, sgn (x j) * β j * b j]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have : IsProbabilityMeasure (ampBox u) := by unfold ampBox; infer_instance
  have hc : Continuous (Function.uncurry (fun y β => g2 (m β) (vz z) y)) := by
    unfold Function.uncurry g2
    fun_prop
  have he (y : E2) :
      ENNReal.ofReal (pHT (vz z) a b x y) ≤
       ∫⁻ β, ENNReal.ofReal (g2 (m β) (vz z) y) ∂ampBox u := by
    have hh := enorm_integral_le_lintegral_enorm (μ := ampBox u) (fun β => g2 (m β) (vz z) y)
    have hg (β) : 0 ≤ g2 (m β) (vz z) y := by unfold g2; positivity
    have h0 : 0 ≤ ∫ β, g2 (m β) (vz z) y ∂ampBox u := integral_nonneg hg
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hg _),
      abs_of_nonneg h0] at hh
    exact hh
  refine (lintegral_mono he).trans ?_
  rw [lintegral_lintegral_swap (f := fun y β => ENNReal.ofReal (g2 (m β) (vz z) y))
      hc.measurable.ennreal_ofReal.aemeasurable]
  have hg (β) := gauss_total (m β) _ hv
  unfold intE2 at hg
  simp [hg]

variable {ι : Type} [Fintype ι]

theorem meas_both (S : Finset ι) (f g : ι → E2 → ℝ) (M : ι → ℝ)
    (hf : ∀ i y, 0 ≤ f i y) (hg : ∀ i y, 0 ≤ g i y)
    (hmf : ∀ i, Measurable (f i)) (hmg : ∀ i, Measurable (g i))
    (hbf : ∀ i, intE2 (fun x => ENNReal.ofReal (f i x)) ≤ ENNReal.ofReal (M i))
    (hbg : ∀ i, intE2 (fun x => ENNReal.ofReal (g i x)) ≤ ENNReal.ofReal 1)
    (hM : ∀ i, 0 ≤ M i) (w b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) :
    intE2 (fun y => ENNReal.ofReal ((∑ i ∈ S, w i * f i y) + ∑ i, b i * g i y)) ≤
      ENNReal.ofReal ((∑ i ∈ S, w i * M i) + ∑ i, b i) := by
  have h (y) := ENNReal.ofReal_add
    (Finset.sum_nonneg (s := S) (fun i _ => mul_nonneg (hw i) (hf i y)))
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (hb i) (hg i y)))
  unfold intE2
  simp_rw [h]
  rw [lintegral_add_left (by fun_prop), ENNReal.ofReal_add
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hM i))
      (Finset.sum_nonneg fun i _ => hb i)]
  exact add_le_add (measurable_row S f M hf hmf hbf hM w hw)
    (by simpa [intE2] using (measurable_row Finset.univ g (fun _ => 1) hg hmg hbg
      (fun _ => zero_le_one) b hb))

theorem unit_both (h : PlusUnit) (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (S : Finset ι) (x : ι → Bool) (w b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) :
    uInt (fun y => ENNReal.ofReal
      ((∑ i ∈ S, w i * |walsh (pHTUnit (vz z) U) (fun _ => x i) y|) +
        ∑ i, b i * pHTUnit (vz z) U (fun _ => x i) y)) ≤
    ENNReal.ofReal ((∑ i ∈ S, w i * Real.exp (-gammaZ z * SqueezeSense.hw (fun _ : Fin 1 => x i))) +
      ∑ i, b i) := by
  let A := fun (s : Finset ι) (v : ι → ℝ) (k : Bool) =>
    ∑ i ∈ s, if x i = k then v i else 0
  have ha (s v k) (hv : ∀ i, 0 ≤ v i) : 0 ≤ A s v k :=
    Finset.sum_nonneg fun i _ => by split <;> simp [hv]
  have he (s : Finset ι) (v : ι → ℝ) (g : Bool → ℝ) : (∑ i ∈ s, v i * g (x i)) =
      A s v false * g false + A s v true * g true := by
    unfold A
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hi : x i <;> simp
  have hw' (y : List E2) := he S w (fun u => |walsh (pHTUnit (vz z) U) (fun _ => u) y|)
  have hb' (y : List E2) := he Finset.univ b (fun u => pHTUnit (vz z) U (fun _ => u) y)
  have hb'' : ∑ i, b i = A Finset.univ b false + A Finset.univ b true := by
    simpa only [mul_one] using he Finset.univ b (fun _ => 1)
  simp_rw [hw',hb',hb'']
  rw [he S w (fun u => Real.exp (-gammaZ z * SqueezeSense.hw (fun _ : Fin 1 => u)))]
  simpa [SqueezeSense.hw, add_assoc] using h z hz U hU _ _ _ _ (ha S w false hw) (ha S w true hw)
    (ha Finset.univ b false hb) (ha Finset.univ b true hb)

theorem reweight_both {X : Type} {I : (X → ENNReal) → ENNReal} (hI : Lower I)
    (S : Finset ι) (w b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (f g : ι → X → ℝ) (hf : ∀ i x, 0 ≤ f i x) (hg : ∀ i x, 0 ≤ g i x)
    (M m C : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (he : ∀ i, M i = m i * C i)
    (h : ∀ W B : ι → ℝ, (∀ i, 0 ≤ W i) → (∀ i, 0 ≤ B i) →
      I (fun x => ENNReal.ofReal ((∑ i ∈ S, W i * f i x) + ∑ i, B i * g i x)) ≤
        ENNReal.ofReal ((∑ i ∈ S, W i * C i) + ∑ i, B i))
    (F G : X → ι → List TOut → ℝ)
    (hFG : ∀ x (W B : ι → ℝ), (∀ i, 0 ≤ W i) → (∀ i, 0 ≤ B i) →
      tInt (fun l => ENNReal.ofReal ((∑ i ∈ S, W i * F x i l) + ∑ i, B i * G x i l)) ≤
        ENNReal.ofReal ((∑ i ∈ S, W i * m i) + ∑ i, B i)) :
    I (fun x => tInt fun l => ENNReal.ofReal ((∑ i ∈ S, w i * (f i x * F x i l)) +
        ∑ i, b i * (g i x * G x i l))) ≤ ENNReal.ofReal ((∑ i ∈ S, w i * M i) + ∑ i, b i) := by
  simp_rw [he, ← mul_assoc]
  refine le_trans ?_ (h (fun i => w i * m i) b (fun i => mul_nonneg (hw i) (hm i)) hb)
  apply hI.mono
  intro x
  simp_rw [mul_right_comm (w _) (m _)]
  exact hFG x (fun i => w i * f i x) (fun i => b i * g i x)
    (fun i => mul_nonneg (hw i) (hf i x)) (fun i => mul_nonneg (hb i) (hg i x))

end SqueezeSense.HTMixed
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

-- HTWeightedUnitPlus
section
namespace SqueezeSense
open MeasureTheory
namespace WeightedHTUnit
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

end WeightedHTUnit

open WeightedHTUnit in
/-- The signed mixture simultaneously controls two unnormalized masses and
two Walsh factors. This formulation does not split a lower integral into a sum. -/
theorem weighted_ht_unit (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    uInt (fun ys => ENNReal.ofReal (
      a * |walsh (pHTUnit (vz z) U) (fun _ => false) ys| +
      b * |walsh (pHTUnit (vz z) U) (fun _ => true) ys| +
      c * pHTUnit (vz z) U (fun _ => false) ys +
      d * pHTUnit (vz z) U (fun _ => true) ys)) ≤
    ENNReal.ofReal (a + b * Real.exp (-gammaZ z) + c + d) := by
  let δ := Real.exp (-45*z^2/2)/4
  let P := pHTUnit (vz z) U (fun _ => false)
  let Q := pHTUnit (vz z) U (fun _ => true)
  let R := U.dens (vz z) 0
  let w := (a+b*(1+δ))/2
  let g := fun ys => a * ((P ys+Q ys)/2) + b * (|P ys-Q ys|/2) + c * P ys + d * Q ys
  have hg (ys) : 0 ≤ g ys := by
    have hP : 0 ≤ P ys := unit_l41_nonneg z hz _ _ _
    have hQ : 0 ≤ Q ys := unit_l41_nonneg z hz _ _ _
    unfold g
    positivity
  have he (ys) : g ys ≤ (w+c) * P ys + (w+d) * Q ys - (2*b*δ) * R ys := by
    have hh : |P ys - Q ys| ≤ (1+δ)*(P ys + Q ys) - 4*δ*R ys := by
      simpa [P,Q,R,pHTUnit,sgn] using unit_mix_overlap z U hU
        (fun x => x) (fun x => -x) continuous_id continuous_id.neg 0 9 δ
        (by intro; ring) (by intro x hx; nlinarith [hx.1,hx.2]) (by unfold δ; congr 2; ring) ys
    unfold g w
    linarith only [mul_le_mul_of_nonneg_left hh hb]
  have hlin := unit_linear z hz U hU (fun x => x) (fun x => -x)
      continuous_id continuous_id.neg 0 (w+c) (w+d) (2*b*δ)
      (fun ys => by simpa [P,Q,R,pHTUnit,sgn] using (hg ys).trans (he ys))
  refine le_trans ?_ (hlin.trans ?_)
  · apply lower_uInt.mono
    intro ys
    rw [unit_walsh_pos _ _ (fun x => unit_l41_nonneg z hz U x ys), unit_walsh_neg]
    apply ENNReal.ofReal_le_ofReal
    simpa [g,P,Q,R,pHTUnit,sgn] using he ys
  · apply ENNReal.ofReal_le_ofReal
    have hgap : 1 - δ ≤ Real.exp (-gammaZ z) := by
      unfold δ gammaZ
      have hm := Real.exp_le_exp.mpr (show -25*z^2 ≤ -45*z^2/2 by nlinarith [sq_nonneg z])
      linarith [Real.add_one_le_exp (-(Real.exp (-25*z^2)/30)), Real.exp_pos (-25*z^2)]
    unfold w
    linarith only [mul_le_mul_of_nonneg_left hgap hb]
end SqueezeSense
end

-- HTMixTree
section
namespace SqueezeSense.HTMixed
open MeasureTheory TestingTree HTLeaf

noncomputable def base (v : ℝ) (s : ℕ → Bool) : TTree → ℕ → List TOut → ℝ
  | .leaf, _, [] => 1
  | .coin next, t, .inl y :: rest => coinDens y * base v s (next y) t rest
  | .cond2 τ a d next, t, .inl y :: rest =>
      pHT v a d (fun j => s (t + j)) y * base v s (next y) (t + τ) rest
  | .unit U next, t, .inr ys :: rest =>
      pHTUnit v U (fun _ => s t) ys * base v s (next ys) (t + 1) rest
  | _, _, _ => 0

private theorem base_eq (B : TTree) (v : ℝ) (s : ℕ → Bool) (t n : ℕ)
    (hB : B.Valid ((t+n : ℕ) : ℝ) (t+n) t) (l : List TOut) :
    conditional B v t l (fun i : Fin n => s (t+i)) =
      base v s B t l := by
  induction B generalizing t n l with
  | leaf =>
    rw [TTree.Valid] at hB
    have hn : n = 0 := by omega
    subst n
    cases l <;> simp [TTree.dens,base,conditional,ampBox]
  | coin next ih =>
    rw [TTree.Valid] at hB
    cases l with
    | nil => simp [TTree.dens,base,conditional]
    | cons o l =>
      cases o with
      | inl y =>
        rw [base, ← ih y t n (hB y)]
        simp only [conditional, TTree.dens, integral_const_mul]
      | inr ys => simp [TTree.dens,base,conditional]
  | cond2 u a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨_, hu, _, _, hn⟩ := hB
    cases l with
    | nil => simp [TTree.dens,base,conditional]
    | cons o l =>
      cases o with
      | inr ys => simp [TTree.dens,base,conditional]
      | inl y =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ n)
        have hb := hn y
        rw [← Nat.add_assoc] at hb
        rw [bits_split,cond_split,ih y (t+u) k hb,base]
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hu, _, hn⟩ := hB
    cases l with
    | nil => simp [TTree.dens,base,conditional]
    | cons o l =>
      cases o with
      | inl y => simp [TTree.dens,base,conditional]
      | inr ys =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
        have hb := hn ys
        rw [← Nat.add_assoc] at hb
        rw [bits_split,unit_split,ih ys (t+1) k hb,base]
        simp only [Fin.val_eq_zero, Nat.add_zero]

theorem base_eq_start {T : ℕ} (B : TTree) (v : ℝ) (s : Fin T → Bool) (hB : B.IsTTimeTree T)
    (l : List TOut) : conditional B v 0 l s =
      base v (extendBits s) B 0 l := by
  have hh := base_eq B v (extendBits s) 0 T (by simpa [TTree.IsTTimeTree] using hB) l
  rw [show (fun i : Fin T => extendBits s (0+i)) = s by ext; simp [extendBits]] at hh
  exact hh

/-- Continue to transport both groups of coefficients inside the same
lower integral after each observation, including random adaptive branches. -/
theorem mixed_tree (h46 : L46) (z : ℝ) (hz : 1 ≤ z)
    (T t : ℕ) (S : Finset (Fin T → Bool)) (B : TTree) (hB : B.Valid T T t)
    (w r : (Fin T → Bool) → ℝ) (hw' : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) :
    tInt (fun l => ENNReal.ofReal ((∑ i ∈ S, w i * B.walshProdHT (vz z) (extendBits i) t l) +
      ∑ i, r i * base (vz z) (extendBits i) B t l)) ≤
      ENNReal.ofReal ((∑ i ∈ S, w i * Real.exp (-gammaZ z * htCount i t)) + ∑ i, r i) := by
  obtain ⟨_, hC, hcoin⟩ := h46 z hz
  induction B generalizing t w r with
  | leaf =>
    rw [TTree.Valid] at hB
    refine (tInt_cons_le _).trans ?_
    simp only [base, TTree.walshProdHT, mul_zero, mul_one, Finset.sum_const_zero, ENNReal.ofReal_zero,
      lower_tInt.zero, lower_intE2.zero, lower_uInt.zero, add_zero, hB, htCount_end,
      Nat.cast_zero, Real.exp_zero, le_refl]
  | coin next ih =>
    rw [TTree.Valid] at hB
    refine (tInt_cons_le _).trans ?_
    simp only [base, TTree.walshProdHT, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero,
      lower_tInt.zero, lower_uInt.zero, zero_add, add_zero]
    have hpos (y : E2) : 0 ≤ coinDens y := by unfold coinDens; split <;> norm_num
    exact reweight_both lower_intE2 S w r hw' hr (fun _ => coinDens) (fun _ => coinDens)
      (fun _ => hpos) (fun _ => hpos)
      (fun i => Real.exp (-gammaZ z * htCount i t))
      (fun i => Real.exp (-gammaZ z * htCount i t)) (fun _ => 1)
      (fun _ => (Real.exp_pos _).le) (fun _ => (mul_one _).symm)
      (meas_both S _ _ _ (fun _ => hpos) (fun _ => hpos)
        (fun _ => measurable_coinDens) (fun _ => measurable_coinDens)
        (fun _ => by simpa using hcoin) (fun _ => by simpa using hcoin) (fun _ => zero_le_one))
      (fun y i => (next y).walshProdHT (vz z) (extendBits i) t)
      (fun y i => base (vz z) (extendBits i) (next y) t)
      (fun y => ih y t (hB y))
  | cond2 τ a b next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hτ, hle, hab, _, hn⟩ := hB
    refine (tInt_cons_le _).trans ?_
    simp only [base, TTree.walshProdHT, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero,
      lower_tInt.zero, lower_uInt.zero, zero_add, add_zero]
    have hp (x y) : 0 ≤ pHT (vz z) a b x y :=
      integral_nonneg fun _ => by unfold g2 vz; positivity
    exact reweight_both lower_intE2 S w r hw' hr
      (fun i y => |walsh (pHT (vz z) a b) (fun j => extendBits i (t+j)) y|)
      (fun i => pHT (vz z) a b (fun j => extendBits i (t+j)))
      (fun _ _ => abs_nonneg _) (fun _ => hp _)
      (fun i => Real.exp (-gammaZ z * htCount i t))
      (fun i => Real.exp (-gammaZ z * htCount i (t+τ)))
      (fun i => Real.exp (-gammaZ z * hw (fun j : Fin τ => extendBits i (t+j))))
      (fun _ => (Real.exp_pos _).le) (fun i => decay_split i z t τ hle)
      (meas_both S _ _ _ (fun _ _ => abs_nonneg _) (fun _ => hp _)
        (fun i => (meas_walsh (vz z) a b (fun j => extendBits i (t+j))).abs)
        (fun i => meas_pHT (vz z) a b (fun j => extendBits i (t+j)))
        (fun i => by
          simpa only [intE2, eLpNorm_one_eq_lintegral_enorm, Real.enorm_eq_ofReal_abs] using
            hC τ hτ a b hab (fun j => extendBits i (t+j)))
        (fun _ => gaussian_mass z hz a b _) (fun _ => (Real.exp_pos _).le))
      (fun y i => (next y).walshProdHT (vz z) (extendBits i) (t+τ))
      (fun y i => base (vz z) (extendBits i) (next y) (t+τ))
      (fun y => ih y (t+τ) (hn y))
  | unit U next ih =>
    rw [TTree.Valid] at hB
    obtain ⟨hle, hu, hn⟩ := hB
    refine (tInt_cons_le _).trans ?_
    simp only [base, TTree.walshProdHT, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero,
      lower_tInt.zero, lower_intE2.zero, zero_add, add_zero]
    exact reweight_both lower_uInt S w r hw' hr
      (fun i y => |walsh (pHTUnit (vz z) U) (fun _ => extendBits i t) y|)
      (fun i => pHTUnit (vz z) U (fun _ => extendBits i t))
      (fun _ _ => abs_nonneg _) (fun _ => unit_l41_nonneg z hz U _)
      (fun i => Real.exp (-gammaZ z * htCount i t))
      (fun i => Real.exp (-gammaZ z * htCount i (t+1)))
      (fun i => Real.exp (-gammaZ z * hw (fun _ : Fin 1 => extendBits i t)))
      (fun _ => (Real.exp_pos _).le)
      (fun i => by simpa only [Fin.val_eq_zero, Nat.add_zero] using decay_split i z t 1 hle)
      (unit_both weighted_ht_unit z hz U (unit_shift_valid hu) S (fun i => extendBits i t))
      (fun y i => (next y).walshProdHT (vz z) (extendBits i) (t+1))
      (fun y i => base (vz z) (extendBits i) (next y) (t+1))
      (fun y => ih y (t+1) (hn y))

end SqueezeSense.HTMixed
end

-- WeightedHT
section
namespace SqueezeSense
namespace HTMixed
open MeasureTheory HTLeaf

variable {T : ℕ}

private noncomputable def weights (r : (Fin T → Bool) → PMF (Fin T → Bool))
    (b : (Fin T → Bool) → ENNReal) (x : Fin T → Bool) : ℝ :=
  ∑ s, (b s).toReal * (r s x).toReal

private lemma weights_nonneg (r : (Fin T → Bool) → PMF (Fin T → Bool))
    (b : (Fin T → Bool) → ENNReal) (x) : 0 ≤ weights r b x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma weights_mass (r : (Fin T → Bool) → PMF (Fin T → Bool))
    (b : (Fin T → Bool) → ENNReal) : ∑ x, weights r b x = ∑ s, (b s).toReal := by
  unfold weights
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hh := (r s).tsum_coe
  rw [tsum_fintype] at hh
  rw [← Finset.mul_sum, ← ENNReal.toReal_sum (fun x _ => (r s).apply_ne_top x), hh,
    ENNReal.toReal_one, mul_one]

private lemma weights_law (r : (Fin T → Bool) → PMF (Fin T → Bool))
    (b : (Fin T → Bool) → ENNReal) (hb : ∀ s, b s ≠ ⊤) (z : ℝ)
    (B : TTree) (hB : B.IsTTimeTree T) (l : List TOut) :
    (∑ s, b s * B.leafLaw (vz z) (htLaw (r s)) l) =
      ENNReal.ofReal (∑ x, weights r b x * base (vz z) (extendBits x) B 0 l) := by
  have hv : 0 ≤ vz z := by unfold vz; positivity
  have hn (x : Fin T → Bool) : 0 ≤ conditional B (vz z) 0 l x :=
    integral_nonneg fun _ => pwDens_nonneg _ hv _ _ _
  simp_rw [weights, Finset.sum_mul, ← base_eq_start B (vz z) _ hB l, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [← Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg (fun x _ => mul_nonneg ENNReal.toReal_nonneg (hn x))))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_expansion B hv, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb s)]

private lemma deviation (p q : PMF (Fin T → Bool)) (z : ℝ) (B : TTree) (l : List TOut) :
    (∑ s ∈ nonzeroStrs T,
      ediff (B.leafLaw (vz z) (if s = zeroStr T then htLaw p else htLaw q) l)
        (B.leafLaw (vz z) (if zeroStr T = zeroStr T then htLaw p else htLaw q) l)) =
      (nonzeroStrs T).card * ediff (B.leafLaw (vz z) (htLaw p) l) (B.leafLaw (vz z) (htLaw q) l) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [if_neg (Finset.mem_filter.mp hs).2, if_pos rfl, ediff, ediff, add_comm]

end HTMixed
open HTMixed HTLeaf MeasureTheory

theorem ht_budget (h40 : L40) (h46 : L46) (T : ℕ) (hT : 1 ≤ T)
    (z : ℝ) (hz : 1 ≤ z) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ T)
    (p q : PMF (Fin T → Bool)) (hpq : MatchingMarginals (T - c) p q) :
    BlockBudget z (fun s => if s = zeroStr T then htLaw p else htLaw q)
      (l1Dist p q / 2 * (∑ r ∈ Finset.range c, (T.choose r : ℝ)) *
        Real.exp (-gammaZ z * ((T : ℝ) - c + 1))) := by
  intro B hB a b ha hb
  let r := fun s => if s = zeroStr T then p else q
  let S := Finset.univ.filter (fun s : Fin T → Bool => T-c < hw s)
  let A := a.toReal * ((nonzeroStrs T).card : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hAe : ENNReal.ofReal A = a * (nonzeroStrs T).card := by
    unfold A
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_natCast]
  have hd : 0 ≤ l1Dist p q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw' := mul_nonneg hA hd
  have hr := weights_nonneg r b
  have HH := mixed_tree h46 z hz T 0 S B hB (fun _ => A * l1Dist p q)
    (weights r b) (fun _ => hw') hr
  refine le_trans ?_ (HH.trans ?_)
  · apply lower_tInt.mono
    intro l
    have hv : 0 ≤ vz z := by unfold vz; positivity
    have hp (x : Fin T → Bool) : 0 ≤ base (vz z) (extendBits x) B 0 l := by
      rw [← base_eq_start B (vz z) x hB]
      exact integral_nonneg fun _ => pwDens_nonneg _ hv _ _ _
    have hh (x : Fin T → Bool) : 0 ≤ B.walshProdHT (vz z) (extendBits x) 0 l := by
      rw [← factor_start B (vz z) x hB]
      exact abs_nonneg _
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun x _ => mul_nonneg hw' (hh x))
        (Finset.sum_nonneg fun x _ => mul_nonneg (hr x) (hp x)), deviation,
      ← weights_law r b hb z B hB l, ← Finset.mul_sum, mul_assoc A, ENNReal.ofReal_mul hA, hAe,
      mul_assoc a]
    refine add_le_add (mul_le_mul_right (mul_le_mul_right (h40 T hT z hz c hc p q hpq B hB l) _) _) ?_
    simp [r,apply_ite htLaw]
  · rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => mul_nonneg hw' (Real.exp_pos _).le)
        (Finset.sum_nonneg fun x _ => hr x), weights_mass,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    simp only [ENNReal.ofReal_toReal (hb _)]
    refine add_le_add ?_ le_rfl
    have hg : 0 ≤ gammaZ z := by unfold gammaZ; positivity
    calc
      _ ≤ ENNReal.ofReal (∑ _s ∈ S, A * l1Dist p q * Real.exp (-gammaZ z * ((T : ℝ)-c+1))) := by
        refine ENNReal.ofReal_mono (Finset.sum_le_sum ?_)
        intro s hs
        rw [htCount_start]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hw'
        refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hg)
        rw [← Nat.cast_sub hc.2]
        exact_mod_cast (show T - c + 1 ≤ hw s from (Finset.mem_filter.mp hs).2)
      _ = ENNReal.ofReal (A * (2 * (l1Dist p q / 2 * (∑ r ∈ Finset.range c, (T.choose r : ℝ)) *
          Real.exp (-gammaZ z * ((T:ℝ)-c+1))))) := by
        unfold S
        rw [Finset.sum_const, nsmul_eq_mul, heavy_card T c hc, Nat.cast_sum]
        congr 1
        ring
      _ = _ := by
        rw [ENNReal.ofReal_mul hA, hAe, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ac_rfl

end SqueezeSense
end

-- GameRelabel
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

namespace FTree
variable {T : ℕ} {α β : Type}

/-- Relabel only the answers, preserving every transcript. -/
def relabel (f : α → β) : FTree T α → FTree T β
  | .stop a => .stop (f a)
  | .coin next => .coin fun y => (next y).relabel f
  | .cond3 τ a b next => .cond3 τ a b fun y => (next y).relabel f
  | .block B next => .block B fun l => (next l).relabel f

theorem relabel_valid (f : α → β) (F : FTree T α) (S : ℝ) (n k : ℕ)
    (h : F.Valid S n k) : (F.relabel f).Valid S n k := by
  induction F generalizing k with
  | stop => exact h
  | coin next ih => exact fun y => ih y k (h y)
  | cond3 τ a b next ih =>
    rw [Valid] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y => ih y _ (h.2.2.2.2 y)⟩
  | block B next ih =>
    rw [Valid] at h
    exact ⟨h.1, h.2.1, fun l => ih l _ (h.2.2 l)⟩

theorem relabel_dens (f : α → β) (F : FTree T α) (v : ℝ) (m : ℕ → ℝ)
    (k : ℕ) (l : List FOut) :
    (F.relabel f).dens v m k l = F.dens v m k l := by
  induction F generalizing l k with
  | stop => cases l <;> rfl
  | coin next ih | cond3 _ _ _ next ih | block _ next ih =>
    cases l with
    | nil => rfl
    | cons x xs => cases x <;> simp [relabel, dens, ih]

theorem relabel_ans (f : α → β) (F : FTree T α) (l : List FOut) :
    (F.relabel f).ans l = (F.ans l).map f := by
  induction F generalizing l with
  | stop => cases l <;> rfl
  | coin next ih | cond3 _ _ _ next ih | block _ next ih =>
    cases l with
    | nil => rfl
    | cons x xs => cases x <;> simp [relabel, ans, ih]

theorem relabel_success (f : α → β) (F : FTree T α) (v : ℝ)
    (q : ProbabilityMeasure (Fin T → ℝ)) (g : β → Bool) :
    (F.relabel f).succProb v q g = F.succProb v q (fun a => g (f a)) := by
  unfold succProb
  congr 1
  funext l
  simp only [leafLaw, relabel_dens, ansInd, relabel_ans]
  cases F.ans l <;> rfl
end FTree

theorem avg_constant {T : ℕ} (hT : 1 ≤ T) (r : ENNReal) :
    avgNonzero (T := T) (fun _ => r) = r := by
  have hcard : (nonzeroStrs T).card = 2 ^ T - 1 := by
    rw [nonzeroStrs, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have ht : 1 < (2 : ℕ) ^ T := one_lt_pow₀ (by norm_num) (by omega)
  have hne : ((2 ^ T - 1 : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast (show 2 ^ T - 1 ≠ 0 by omega)
  have hh : ((2 ^ T - 1 : ℕ) : ENNReal) = 2 ^ T - 1 := by
    rw [ENNReal.natCast_sub]
    simp
  unfold avgNonzero
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← hh, mul_comm, ENNReal.mul_div_cancel_right hne (by simp)]

theorem avg_mono {T : ℕ} {f g : (Fin T → Bool) → ENNReal}
    (h : ∀ s, s ≠ zeroStr T → f s ≤ g s) : avgNonzero f ≤ avgNonzero g :=
  ENNReal.div_le_div_right (Finset.sum_le_sum fun s hs => h s (Finset.mem_filter.mp hs).2) _

theorem testing_l1_ne_pos {T : ℕ} (p q : PMF (Fin T → Bool)) (hne : p ≠ q) :
    0 < l1Dist p q := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp (show (⇑p) ≠ (⇑q) from fun h => hne (DFunLike.coe_injective h))
  have hne' : (p s).toReal ≠ (q s).toReal :=
    fun h => hs ((ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top s) (q.apply_ne_top s)).mp h)
  exact Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨s,Finset.mem_univ _,abs_pos.mpr (sub_ne_zero.mpr hne')⟩

end SqueezeSense
end

-- Direct48
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

theorem direct48 (h27 : L27) (h40 : L40) (h46 : L46) : L48 := by
  intro T hT z hz c hc p q hpq hne n F hF hp hq
  let μ := fun s : Fin T → Bool => if s = zeroStr T then htLaw p else htLaw q
  let C := l1Dist p q / 2 * (∑ r ∈ Finset.range c, (T.choose r : ℝ)) *
        Real.exp (-gammaZ z * ((T : ℝ) - c + 1))
  have hsum : 0 < ∑ r ∈ Finset.range c, (T.choose r : ℝ) :=
    Finset.sum_pos' (fun i _ => by positivity) ⟨0, Finset.mem_range.mpr hc.1, by simp⟩
  have hl := testing_l1_ne_pos p q hne
  have hC : 0 < C := by unfold C; positivity
  have hB : BlockBudget z μ C := ht_budget h40 h46 T hT z hz c hc p q hpq
  let f := fun a : Bool => fun _ : Fin T → Bool => a
  have hs : (2 / 3 : ENNReal) ≤ succ26 (vz z) (F.relabel f) μ := by
    refine (avg_constant hT (2/3)).ge.trans ?_
    apply avg_mono
    intro s hn
    simp only [FTree.relabel_success, μ, if_neg hn, if_true, f]
    refine le_trans ?_ (mul_le_mul_right (add_le_add hp hq) _)
    rw [← two_mul, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
  have hr := block_solves h27 hT z hz μ C hC hB n _ (F.relabel_valid f _ _ _ hF) hs
  refine le_trans (le_of_eq ?_) hr
  unfold C
  rw [neg_mul (gammaZ z), Real.exp_neg (gammaZ z * _), gammaZ, show Real.exp (-25 * z ^ 2) / 30 * ((T : ℝ) - c + 1) =
    Real.exp (-25 * z ^ 2) * ((T : ℝ) - c + 1) / 30 by ring]
  field_simp
end SqueezeSense
end

-- Solutions.Lemma27
section
open MeasureTheory SqueezeSense

namespace SqueezeSense.ProductShift

variable {X : Type} [MeasurableSpace X]

private lemma ediff_meas {f g : X → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => ediff (f x) (g x)) :=
  (hf.sub hg).add (hg.sub hf)

private lemma sub_lintegral_le (μ : Measure X) (f g : X → ENNReal) (hg : Measurable g) :
    (∫⁻ x, f x ∂μ) - (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f x - g x ∂μ := by
  rw [tsub_le_iff_right, ← lintegral_add_right _ hg]
  exact lintegral_mono fun _ => le_tsub_add

private lemma ediff_lintegral_le (μ : Measure X) (f g : X → ENNReal)
    (hf : Measurable f) (hg : Measurable g) :
    ediff (∫⁻ x, f x ∂μ) (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, ediff (f x) (g x) ∂μ := by
  unfold ediff
  rw [lintegral_add_left (show Measurable (fun x => f x - g x) from hf.sub hg)]
  exact add_le_add (sub_lintegral_le μ f g hg) (sub_lintegral_le μ g f hf)

private noncomputable def gap (f g : E2 → ENNReal) : ENNReal :=
  ∫⁻ y, ediff (f y) (g y)

private lemma gap_triangle {f g h : E2 → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    gap f h ≤ gap f g + gap g h := by
  unfold gap
  rw [← lintegral_add_left (ediff_meas hf hg)]
  apply lintegral_mono
  intro y
  unfold ediff
  refine (add_le_add (tsub_le_tsub_add_tsub (b := g y))
    (tsub_le_tsub_add_tsub (b := g y))).trans_eq ?_
  ac_rfl

/-- Mixing both densities against the same random translation contracts their L¹ gap. -/
private lemma gap_shift (μ : Measure X) [IsProbabilityMeasure μ] (u : X → E2)
    (hu : Measurable u) {f g : E2 → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    gap (fun y => ∫⁻ x, f (y - u x) ∂μ) (fun y => ∫⁻ x, g (y - u x) ∂μ) ≤ gap f g := by
  unfold gap
  refine (lintegral_mono (fun y => ediff_lintegral_le μ (fun x => f (y - u x))
    (fun x => g (y - u x)) (hf.comp (measurable_const.sub hu))
      (hg.comp (measurable_const.sub hu)))).trans_eq ?_
  have hm : Measurable (fun p : E2 × X => ediff (f (p.1 - u p.2)) (g (p.1 - u p.2))) :=
    (ediff_meas hf hg).comp (measurable_fst.sub (hu.comp measurable_snd))
  rw [lintegral_lintegral_swap (f := fun y x => ediff (f (y - u x)) (g (y - u x)))
    hm.aemeasurable]
  have ht (x : X) : (∫⁻ y, ediff (f (y - u x)) (g (y - u x))) =
      ∫⁻ y, ediff (f y) (g y) :=
    lintegral_sub_right_eq_self (fun y => ediff (f y) (g y)) (u x)
  simp only [ht, lintegral_const, measure_univ, mul_one]

private noncomputable def mixture (v : ℝ) (u : X → E2) (μ : Measure X) (y : E2) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (g2 (u x) v y) ∂μ

private lemma kernel_meas (v : ℝ) {u w : X → E2} (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun x => ENNReal.ofReal (g2 (u x) v (w x))) := by
  unfold g2
  apply Measurable.ennreal_ofReal
  fun_prop

private lemma mixture_meas (v : ℝ) {u : X → E2} (hu : Measurable u)
    (μ : Measure X) [SFinite μ] : Measurable (mixture v u μ) := by
  unfold mixture
  apply Measurable.lintegral_prod_right
  exact kernel_meas v (hu.comp measurable_snd) measurable_fst

variable {τ : ℕ}

private noncomputable def total (u : Fin τ → X → E2) (x : Fin τ → X) : E2 :=
  ∑ j, u j (x j)

private lemma total_meas {u : Fin τ → X → E2} (hu : ∀ j, Measurable (u j)) :
    Measurable (total u) := by
  unfold total
  exact Finset.measurable_sum _ (fun j _ => (hu j).comp (measurable_pi_apply j))

omit [MeasurableSpace X] in
private lemma total_update (u : Fin τ → X → E2) (x : Fin τ → X) (i : Fin τ) (m : X) :
    total u (Function.update x i m) =
      (∑ j ∈ Finset.univ.erase i, u j (x j)) + u i m := by
  unfold total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Integrating out a selected block yields its own density translated by the sum
of the remaining blocks. -/
private lemma split_mixture (v : ℝ) {u : Fin τ → X → E2} (hu : ∀ j, Measurable (u j))
    (μ : Fin τ → Measure X) [∀ j, IsProbabilityMeasure (μ j)] (i : Fin τ) (x₀ : Fin τ → X) :
    mixture v (total u) (Measure.pi μ) =
      fun y => ∫⁻ x, mixture v (u i) (μ i)
        (y - ∑ j ∈ Finset.univ.erase i, u j (Function.updateFinset x₀ (Finset.univ.erase i) x j))
          ∂Measure.pi (fun j : Finset.univ.erase i => μ j) := by
  funext y
  unfold mixture
  rw [lintegral_eq_lmarginal_univ x₀, lmarginal_erase' _
    (kernel_meas v (total_meas hu) measurable_const) (Finset.mem_univ i)]
  unfold lmarginal
  simp only [total_update, g2, sub_add_eq_sub_sub]

private lemma gap_coordinate [Nonempty X] (v : ℝ) {u : Fin τ → X → E2}
    (hu : ∀ j, Measurable (u j)) (μ ν : Fin τ → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (i : Fin τ) (same : ∀ j, j ≠ i → μ j = ν j) :
    gap (mixture v (total u) (Measure.pi μ)) (mixture v (total u) (Measure.pi ν)) ≤
      gap (mixture v (u i) (μ i)) (mixture v (u i) (ν i)) := by
  let s := Finset.univ.erase i
  let x₀ : Fin τ → X := fun _ => Classical.arbitrary X
  have eq : (fun j : s => μ j) = (fun j : s => ν j) := by
    funext j
    exact same j (Finset.mem_erase.mp j.property).1
  rw [split_mixture v hu μ i x₀, split_mixture v hu ν i x₀, eq]
  apply gap_shift _ _ _ (mixture_meas v (hu i) (μ i)) (mixture_meas v (hu i) (ν i))
  exact Finset.measurable_sum _ (fun j _ => (hu j).comp
    ((measurable_pi_apply j).comp (measurable_updateFinset (s := s) (x := x₀))))

/-- Replace the block distributions one at a time. The conditional law of the
other blocks is shared by the two adjacent products. -/
private lemma gap_product [Nonempty X] (v : ℝ) {u : Fin τ → X → E2}
    (hu : ∀ j, Measurable (u j)) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    gap (mixture v (total u) (Measure.pi fun _ => μ))
      (mixture v (total u) (Measure.pi fun _ => ν)) ≤
      ∑ i, gap (mixture v (u i) μ) (mixture v (u i) ν) := by
  let ρ (s : Finset (Fin τ)) (i : Fin τ) := if i ∈ s then μ else ν
  have (s : Finset (Fin τ)) : ∀ i, IsProbabilityMeasure (ρ s i) := by
    intro i
    unfold ρ
    split <;> infer_instance
  have H (s : Finset (Fin τ)) : gap (mixture v (total u) (Measure.pi (ρ s)))
      (mixture v (total u) (Measure.pi fun _ => ν)) ≤
      ∑ i ∈ s, gap (mixture v (u i) μ) (mixture v (u i) ν) := by
    induction s using Finset.induction with
    | empty => simp [ρ, gap, ediff]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hstep := gap_coordinate v hu (ρ (insert i s)) (ρ s) i
        (fun j hj => by simp [ρ, hj])
      refine (gap_triangle (mixture_meas v (total_meas hu) _)
        (mixture_meas v (total_meas hu) (Measure.pi (ρ s)))).trans (add_le_add ?_ ih)
      simpa [ρ, hi] using hstep
  simpa [ρ] using H Finset.univ

variable {T : ℕ}

private lemma vec_meas (a b : Fin T → ℝ) :
    Measurable (fun m => vec2 (a ⬝ᵥ m) (b ⬝ᵥ m)) := by
  apply Continuous.measurable
  unfold vec2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun m => a ⬝ᵥ m)
    unfold dotProduct
    fun_prop
  · change Continuous (fun m => b ⬝ᵥ m)
    unfold dotProduct
    fun_prop

private lemma vec_total (a b : Fin τ → Fin T → ℝ) :
    total (fun i m => vec2 (a i ⬝ᵥ m) (b i ⬝ᵥ m)) =
      fun ms => vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i) := by
  funext ms
  unfold total
  induction (Finset.univ : Finset (Fin τ)) using Finset.induction with
  | empty => ext j; fin_cases j <;> simp [vec2]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    ext j
    fin_cases j <;> simp [vec2]

private lemma avg_le (F : (Fin T → Bool) → ENNReal)
    (D : Fin τ → (Fin T → Bool) → ENNReal) (B : ENNReal)
    (hF : ∀ s, F s ≤ ∑ i, D i s)
    (hD : ∀ i, avgNonzero (fun s => (1 / 2 : ENNReal) * D i s) ≤ B) :
    avgNonzero (fun s => (1 / 2 : ENNReal) * F s) ≤ τ * B := by
  calc
    _ ≤ avgNonzero (fun s => (1 / 2 : ENNReal) * ∑ i, D i s) := by
      unfold avgNonzero
      apply ENNReal.div_le_div_right
      exact Finset.sum_le_sum fun s _ => mul_le_mul_right (hF s) _
    _ = ∑ i, avgNonzero (fun s => (1 / 2 : ENNReal) * D i s) := by
      simp only [avgNonzero, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ _i : Fin τ, B := Finset.sum_le_sum fun i _ => hD i
    _ = τ * B := by simp [nsmul_eq_mul]

end SqueezeSense.ProductShift

open SqueezeSense.ProductShift

theorem l27_direct (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (τ : ℕ) (hτ : 1 ≤ τ)
    (a b : Fin τ → Fin T → ℝ) (hab : ∀ i j, a i j ^ 2 + b i j ^ 2 ≤ 1) :
    avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
        ediff
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ => ((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ =>
              ((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))) ≤
      (τ : ENNReal) *
        ⨆ (a' : Fin T → ℝ) (b' : Fin T → ℝ) (_ : ∀ j, a' j ^ 2 + b' j ^ 2 ≤ 1),
          avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
            ediff
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ)))
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))
    := by
  -- Contraction uses only that each input law has total mass one.
  have _domain := And.intro hT (And.intro hz hτ)
  let D (i : Fin τ) (s : Fin T → Bool) :=
    gap (mixture (vz z) (fun m => vec2 (a i ⬝ᵥ m) (b i ⬝ᵥ m)) (q s))
      (mixture (vz z) (fun m => vec2 (a i ⬝ᵥ m) (b i ⬝ᵥ m)) (q (zeroStr T)))
  apply avg_le _ D
  · intro s
    have H := gap_product (vz z) (fun i => vec_meas (a i) (b i)) (q s) (q (zeroStr T))
    rw [vec_total] at H
    exact H
  · intro i
    exact le_iSup_of_le (a i) (le_iSup_of_le (b i) (le_iSup_of_le (hab i) le_rfl))
end

-- LowerLocal
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

theorem ht_rates (coin_total : intE2 (fun y => ENNReal.ofReal (coinDens y)) = 1)
    (h41 : L41) (h45 : L45) : L46 := by
  intro z hz
  refine ⟨?_, ?_, ?_⟩
  · intro U hU σ
    refine (h41 z hz U hU σ).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := Real.exp_le_exp.mpr (show -25 * z^2 ≤ -45 * z^2 / 2 by nlinarith [sq_nonneg z])
    unfold gammaZ
    linarith [Real.exp_pos (-25 * z ^ 2)]
  · intro t ht a d had σ
    refine (h45 z hz t ht a d had σ).trans (le_of_eq ?_)
    unfold gammaZ
    ring_nf
  · simp [coin_total]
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

-- HTLocal
section
open MeasureTheory
namespace SqueezeSense
namespace HTLocal

variable {t r s : ℕ}

private def join {A : Type} (e : Fin s ⊕ Fin r ≃ Fin t) (x : Fin s → A) (u : Fin r → A) :
    Fin t → A := fun i => Sum.elim x u (e.symm i)

private lemma split_support (σ : Fin t → Bool) :
    ∃ (s : ℕ) (e : Fin s ⊕ Fin (hw σ) ≃ Fin t),
      (∀ i, σ (e (.inl i)) = false) ∧ (∀ j, σ (e (.inr j)) = true) := by
  let p := fun i => σ i = true
  let L := (Fintype.equivFin {i // ¬p i}).symm
  let R := (Fintype.equivFinOfCardEq (α := {i // p i})
    (show Fintype.card {i // p i} = hw σ by rw [Fintype.card_subtype]; rfl)).symm
  refine ⟨_, (L.sumCongr R).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl p)), ?_, ?_⟩
  · intro i
    exact Bool.eq_false_iff.mpr (L i).2
  · exact fun i => (R i).2

private lemma avg_join (e : Fin s ⊕ Fin r ≃ Fin t) (f : (Fin t → Bool) → ℝ) :
    avgAll f = avgAll (fun x => avgAll (fun u => f (join e x u))) := by
  let E := (Equiv.sumArrowEquivProdArrow (Fin s) (Fin r) Bool).symm.trans
    (e.arrowCongr (Equiv.refl Bool))
  have hE (x u) : E (x,u) = join e x u := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp [E,join]
  have hc : t = s + r := by simpa using (Fintype.card_congr e).symm
  unfold avgAll
  rw [← E.sum_comp f, Fintype.sum_prod_type, ← Finset.sum_div]
  simp only [hE]
  rw [div_div, show (2:ℝ)^t = 2^r * 2^s by rw [hc,pow_add,mul_comm]]

private lemma sign_join (e : Fin s ⊕ Fin r ≃ Fin t) (σ : Fin t → Bool)
    (hL : ∀ i, σ (e (.inl i)) = false) (hR : ∀ j, σ (e (.inr j)) = true)
    (x : Fin s → Bool) (u : Fin r → Bool) :
    walshSign (join e x u) σ = (-1:ℝ)^hw u := by
  rw [walshSign_product, ← e.prod_comp, Fintype.prod_sum_type]
  simp only [hL,hR, join, e.symm_apply_apply, Sum.elim_inr, Bool.false_eq_true, if_false,
    if_true, Finset.prod_const_one, one_mul, sgn, ← Finset.prod_filter, Finset.prod_const, hw]

private noncomputable def shift (w : Fin t → E2) (x : Fin t → Bool) (β : Fin t → ℝ) :
    E2 := ∑ j, (sgn (x j) * β j) • w j

private lemma shift_cont (w : Fin t → E2) (x : Fin t → Bool) : Continuous (shift w x) := by
  unfold shift
  fun_prop

private lemma shift_join (e : Fin s ⊕ Fin r ≃ Fin t)
    (w : Fin t → E2) (x : Fin s → Bool) (u : Fin r → Bool) (b : Fin s → ℝ) (c : Fin r → ℝ) :
    shift w (join e x u) (join e b c) =
      shift (fun i => w (e (.inl i))) x b + shift (fun j => w (e (.inr j))) u c := by
  unfold shift
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp [join]

private lemma shift_vec (a b : Fin t → ℝ) (x : Fin t → Bool) (β : Fin t → ℝ) :
    vec2 (∑ j, sgn (x j) * β j * a j) (∑ j, sgn (x j) * β j * b j) =
      shift (fun i => vec2 (a i) (b i)) x β := by
  unfold shift
  induction (Finset.univ : Finset (Fin t)) using Finset.induction with
  | empty => ext i; fin_cases i <;> simp [vec2]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, ← ih]
    ext i
    fin_cases i <;> simp [vec2]

private lemma int_join (e : Fin s ⊕ Fin r ≃ Fin t) (f : (Fin t → ℝ) → ℝ) :
    (∫ a, f a ∂ampBox t) =
      ∫ a, f (join e a.1 a.2) ∂(ampBox s).prod (ampBox r) := by
  let μ := (ampLaw : Measure ℝ)
  have hp := measurePreserving_arrowCongr' (fun _ : Fin s ⊕ Fin r => μ) (fun _ : Fin t => μ)
    e (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)
  have hs := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin s ⊕ Fin r => μ)
  unfold ampBox
  rw [← hp.integral_comp' f, ← hs.integral_comp']
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  apply congrArg f
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  change ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin r => ℝ)).symm x)
    (e.symm (e j)) = _
  rw [Equiv.symm_apply_apply]
  cases j <;> simp [join] <;> rfl

private lemma g2_shift (u v y : E2) (d : ℝ) :
    g2 (u + v) d y = g2 v d (y-u) := by
  simp only [g2, sub_sub]

private lemma int_shift (z : ℝ) (y : E2) (w : Fin s → E2) (v : Fin r → E2)
    (x : Fin s → Bool) (u : Fin r → Bool) :
    Integrable (fun a : (Fin s → ℝ) × (Fin r → ℝ) =>
      g2 (shift v u a.2) (vz z) (y - shift w x a.1)) ((ampBox s).prod (ampBox r)) := by
  have hI (k : ℕ) : IsProbabilityMeasure (ampBox k) := by unfold ampBox; infer_instance
  have hc : Continuous (fun a : (Fin s → ℝ) × (Fin r → ℝ) =>
      g2 (shift v u a.2) (vz z) (y - shift w x a.1)) := by
    have hx := shift_cont w x
    have hu := shift_cont v u
    unfold g2
    fun_prop
  apply Integrable.of_bound hc.aestronglyMeasurable ((2 * Real.pi * vz z)⁻¹)
  apply ae_of_all
  intro a
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold g2 vz; positivity)]
  unfold g2
  exact mul_le_of_le_one_right (by unfold vz; positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by unfold vz; positivity)))

private lemma decouple (e : Fin s ⊕ Fin r ≃ Fin t) (σ : Fin t → Bool)
    (hL : ∀ i, σ (e (.inl i)) = false) (hR : ∀ j, σ (e (.inr j)) = true)
    (z : ℝ) (a d : Fin t → ℝ) (y : E2) :
    walsh (pHT (vz z) a d) σ y =
      avgAll (fun x => ∫ b, Br z r (fun j => vec2 (a (e (.inr j))) (d (e (.inr j))))
        (y - shift (fun i => vec2 (a (e (.inl i))) (d (e (.inl i)))) x b) ∂ampBox s) := by
  have hI (k : ℕ) : IsProbabilityMeasure (ampBox k) := by unfold ampBox; infer_instance
  let w := fun i => vec2 (a (e (.inl i))) (d (e (.inl i)))
  let v := fun j => vec2 (a (e (.inr j))) (d (e (.inr j)))
  rw [walsh, avg_join e]
  congr 1
  funext x
  let G := fun (u : Fin r → Bool) (b : Fin s → ℝ) (c : Fin r → ℝ) =>
    g2 (shift v u c) (vz z) (y - shift w x b)
  have he (u) : pHT (vz z) a d (join e x u) y =
      ∫ b, ∫ c, G u b c ∂ampBox r ∂ampBox s := by
    rw [pHT, int_join e]
    simp only [shift_vec, shift_join, g2_shift]
    exact integral_prod _ (int_shift z y w v x u)
  have hint (u : Fin r → Bool) (_ : u ∈ Finset.univ) :
      Integrable (fun b => (-1:ℝ)^hw u * (∫ c, G u b c ∂ampBox r)) (ampBox s) :=
    (int_shift z y w v x u).integral_prod_left.const_mul _
  change avgAll (fun u => walshSign (join e x u) σ * pHT (vz z) a d (join e x u) y) =
    ∫ b, avgAll (fun u => (-1:ℝ)^hw u * (∫ c, G u b c ∂ampBox r)) ∂ampBox s
  simp only [avgAll, sign_join e σ hL hR, he]
  rw [integral_div, integral_finsetSum _ hint]
  simp only [integral_const_mul]

private lemma br_meas (z : ℝ) (w : Fin r → E2) : Measurable (Br z r w) := by
  have hi (x : Fin r → Bool) : Measurable (fun y => ∫ c, g2 (shift w x c) (vz z) y ∂ampBox r) := by
    have hc : Continuous (Function.uncurry (fun (y : E2) c => g2 (shift w x c) (vz z) y)) := by
      have h := shift_cont w x
      dsimp only [Function.uncurry, g2]
      fun_prop
    unfold ampBox
    exact (hc.stronglyMeasurable.integral_prod_right (ν := Measure.pi fun _ : Fin r =>
      (ampLaw : Measure ℝ))).measurable
  change Measurable (fun y => (∑ x : Fin r → Bool,
    (-1:ℝ)^hw x * ∫ c, g2 (shift w x c) (vz z) y ∂ampBox r) / 2^r)
  fun_prop

private lemma translate_avg {B : E2 → ℝ} (hm : Measurable B)
    (w : Fin s → E2) :
    eLpNorm (fun y => avgAll (fun x => ∫ b, B (y - shift w x b) ∂ampBox s)) 1 volume ≤
      eLpNorm B 1 volume := by
  have : IsProbabilityMeasure (ampBox s) := by unfold ampBox; infer_instance
  let f := fun (x : Fin s → Bool) (y : E2) => ∫ b, B (y - shift w x b) ∂ampBox s
  have hc (x : Fin s → Bool) : Measurable (Function.uncurry
      (fun (y : E2) b => B (y - shift w x b))) :=
    hm.comp (measurable_fst.sub ((shift_cont w x).measurable.comp measurable_snd))
  have hf (x : Fin s → Bool) : Measurable (f x) :=
    ((hc x).stronglyMeasurable.integral_prod_right (ν := ampBox s)).measurable
  have hI (x : Fin s → Bool) : (∫⁻ y, ‖f x y‖ₑ) ≤ ∫⁻ y, ‖B y‖ₑ := by
    have hh : Measurable (Function.uncurry (fun (y : E2) b => ‖B (y - shift w x b)‖ₑ)) :=
      (hc x).enorm
    refine le_trans (lintegral_mono fun y => enorm_integral_le_lintegral_enorm
      (μ := ampBox s) (fun b => B (y - shift w x b))) ?_
    rw [lintegral_lintegral_swap hh.aemeasurable]
    simp only [lintegral_sub_right_eq_self (fun y => ‖B y‖ₑ), lintegral_const,
      measure_univ, mul_one, le_refl]
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm]
  change (∫⁻ y, ‖(∑ x, f x y) / (2:ℝ)^s‖ₑ) ≤ _
  have he (y) : ‖(∑ x, f x y) / (2:ℝ)^s‖ₑ ≤ ((2:ENNReal)^s)⁻¹ * ∑ x, ‖f x y‖ₑ := by
    rw [div_eq_inv_mul, enorm_mul]
    have hval : ‖((2:ℝ)^s)⁻¹‖ₑ = ((2:ENNReal)^s)⁻¹ := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [hval]
    exact mul_le_mul_right (enorm_sum_le _ _) _
  refine (lintegral_mono he).trans ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ (fun x _ => (hf x).enorm)]
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => hI x) _) ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

private lemma br_zero (z : ℝ) (hz : 1 ≤ z) (w : Fin 0 → E2) :
    eLpNorm (Br z 0 w) 1 volume = 1 := by
  have ha : IsProbabilityMeasure (ampBox 0) := by unfold ampBox; infer_instance
  have hz' : 0 < z := by linarith
  have hh (y : E2) : Br z 0 w y = g2 0 (vz z) y := by
    simp [Br, hw, avgAll, integral_const, probReal_univ]
  have hp (y : E2) : 0 ≤ g2 0 (vz z) y := by unfold g2 vz; positivity
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [hh, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hp _)]
  exact gauss_total _ _ (by unfold vz; positivity)

private lemma br_combine (h42 : L42) (h43 : L43) (h44 : L44) (z : ℝ) (hz : 1 ≤ z)
    (r : ℕ) (w : Fin r → E2) (bound : ∀ i, ‖w i‖ ≤ 1) :
    eLpNorm (Br z r w) 1 volume ≤ ENNReal.ofReal
      (Real.exp (-(Real.exp (-25 * z ^ 2)) * r / 30)) := by
  rcases r with _ | r
  · simp [br_zero z hz w]
  have h₁ := h43 z hz (r+1) w bound (by omega)
  rcases r with _ | r
  · refine h₁.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    simp only [Nat.zero_add, Nat.cast_one, mul_one]
    have h := Real.exp_le_exp.mpr (show -25 * z^2 ≤ -45*z^2/2 by nlinarith [sq_nonneg z])
    linarith [Real.exp_pos (-25*z^2)]
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (h44 z hz (r+1+1) (by omega)))
    rw [ENNReal.ofReal_min]
    exact le_min h₁ (h42 z hz _ w bound (by omega))

end HTLocal

open HTLocal

/-- Restrict the signed kernel to the support of the Walsh character. The
complement contributes only a mixture of common translations, which is
contractive in L¹. -/
theorem ht_local (h42 : L42) (h43 : L43) (h44 : L44) : L45 := by
  intro z hz t _ a d had σ
  obtain ⟨s, e, hL, hR⟩ := split_support σ
  let w := fun i => vec2 (a (e (.inl i))) (d (e (.inl i)))
  let v := fun j => vec2 (a (e (.inr j))) (d (e (.inr j)))
  have hv (j : Fin (hw σ)) : ‖v j‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vec2, Real.norm_eq_abs]
      using had (e (.inr j))
  rw [funext (decouple e σ hL hR z a d)]
  exact (translate_avg (br_meas z v) w).trans (br_combine h42 h43 h44 z hz _ v hv)
end SqueezeSense
end

-- LargeHT
section
open MeasureTheory Metric
namespace SqueezeSense
namespace LargeHT

variable {r : ℕ}

private noncomputable def center (w : Fin r → E2) (η : Fin r → Bool) (β : Fin r → ℝ) : E2 :=
  ∑ j, (sgn (η j) * β j) • w j

private theorem center_bound (w : Fin r → E2) (hw' : ∀ j, ‖w j‖ ≤ 1)
    (η : Fin r → Bool) :
    ∀ᵐ β ∂ampBox r, ‖center w η β‖ ≤ 3*(r:ℝ)/2 := by
  have ha : ∀ᵐ x ∂(ampLaw : Measure ℝ), x ∈ Set.Icc (1/2:ℝ) (3/2) :=
    ae_restrict_mem measurableSet_Icc
  have hb : ∀ᵐ β ∂ampBox r, ∀ i, β i ∈ Set.Icc (1/2:ℝ) (3/2) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval
      (fun _ : Fin r => (ampLaw : Measure ℝ)) i).quasiMeasurePreserving.ae ha
  filter_upwards [hb] with β hβ
  unfold center
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (3/2 : ℝ) ?_).trans ?_)
  · intro i _
    have hs : |sgn (η i)| = 1 := by unfold sgn; split <;> norm_num
    have h := hβ i
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_nonneg (by linarith [h.1] : 0 ≤ β i)]
    exact mul_le_of_le_one_right (by linarith [h.1]) (hw' i) |>.trans h.2
  · simp [nsmul_eq_mul]
    linarith

private theorem tail_compare {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/10)
    {μ y : E2} (hm : ‖μ‖ ≤ 3*(r:ℝ)/2) (hy : y ∉ ball (0 : E2) (15*(r:ℝ)/8)) :
    g2 μ v y ≤ 5 * Real.exp (-(9/16)*(r:ℝ)^2) * g2 μ (5*v) y := by
  have hnot : 15*(r:ℝ)/8 ≤ ‖y‖ := by simpa [Metric.mem_ball] using hy
  have h : 3*(r:ℝ)/8 ≤ ‖y-μ‖ := by linarith [norm_sub_norm_le y μ]
  have hs : (3*(r:ℝ)/8)^2 ≤ ‖y-μ‖^2 := by gcongr
  have hcmp : -‖y-μ‖^2 / (2*v) ≤ -(9/16)*(r:ℝ)^2 + -‖y-μ‖^2 / (2*(5*v)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hv' (sq_nonneg (r:ℝ))]
  unfold g2
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcmp)
    (show 0 ≤ (2 * Real.pi * v)⁻¹ by positivity)).trans ?_
  rw [Real.exp_add]
  exact le_of_eq (by field_simp)

private theorem tail_prob {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/10)
    {μ : E2} (hm : ‖μ‖ ≤ 3*(r:ℝ)/2) :
    (∫⁻ y in (ball (0 : E2) (15*(r:ℝ)/8))ᶜ, ‖g2 μ v y‖ₑ) ≤
      ENNReal.ofReal (5 * Real.exp (-(9/16)*(r:ℝ)^2)) := by
  let c := 5 * Real.exp (-(9/16)*(r:ℝ)^2)
  have hgoal : (∫⁻ y, ENNReal.ofReal (c * g2 μ (5*v) y)) = ENNReal.ofReal c := by
    have hg := gauss_total μ (5*v) (by positivity)
    unfold intE2 at hg
    have hc : 0 ≤ c := by unfold c; positivity
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg, mul_one]
  change _ ≤ ENNReal.ofReal c
  rw [← hgoal]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s :=
    (ball (0 : E2) (15*(r:ℝ)/8))ᶜ)) (le_refl _))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [Real.enorm_eq_ofReal (show 0 ≤ g2 μ v y by unfold g2; positivity)]
  exact ENNReal.ofReal_le_ofReal (tail_compare hv hv' hm hy)

private theorem kernel_cont (v : ℝ) (w : Fin r → E2) (η : Fin r → Bool) :
    Continuous (Function.uncurry (fun y : E2 => fun β => g2 (center w η β) v y)) := by
  unfold Function.uncurry center g2
  fun_prop

private theorem br_meas (z : ℝ) (w : Fin r → E2) :
    Measurable (Br z r w) := by
  have h (η : Fin r → Bool) :
      Measurable (fun y => ∫ β, g2 (center w η β) (vz z) y ∂ampBox r) := by
    unfold ampBox
    exact ((kernel_cont (vz z) w η).stronglyMeasurable.integral_prod_right
      (ν := Measure.pi fun _ : Fin r => (ampLaw : Measure ℝ))).measurable
  unfold Br avgAll
  unfold center at h
  fun_prop

private theorem mix_tail {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/10)
    (w : Fin r → E2) (hw' : ∀ j, ‖w j‖ ≤ 1) (η : Fin r → Bool) :
    (∫⁻ y in (ball (0 : E2) (15*(r:ℝ)/8))ᶜ, ‖∫ β, g2 (center w η β) v y ∂ampBox r‖ₑ) ≤
      ENNReal.ofReal (5 * Real.exp (-(9/16)*(r:ℝ)^2)) := by
  let _ : IsProbabilityMeasure (ampBox r) := by unfold ampBox; infer_instance
  refine (lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _).trans ?_
  rw [lintegral_lintegral_swap (show Measurable (Function.uncurry
    (fun y : E2 => fun β => ‖g2 (center w η β) v y‖ₑ)) from
    (kernel_cont v w η).measurable.enorm).aemeasurable]
  refine le_trans ?_ (le_of_eq (show (∫⁻ _β, ENNReal.ofReal
    (5 * Real.exp (-(9/16)*(r:ℝ)^2)) ∂ampBox r) = _ by simp))
  apply lintegral_mono_ae
  filter_upwards [center_bound w hw' η] with β hβ
  exact tail_prob hv hv' hβ

private theorem br_tail (z : ℝ) (hz : 1 ≤ z) (w : Fin r → E2) (hw' : ∀ j, ‖w j‖ ≤ 1) :
    (∫⁻ y in (ball (0 : E2) (15*(r:ℝ)/8))ᶜ, ‖Br z r w y‖ₑ) ≤
      ENNReal.ofReal (5 * Real.exp (-(9/16)*(r:ℝ)^2)) := by
  have hz0 : 0 < z := by linarith
  have hv : 0 < vz z := by unfold vz; positivity
  have hv' : vz z ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by nlinarith : 10 ≤ 10*z^2)
  let f := fun η y => ∫ β, g2 (center w η β) (vz z) y ∂ampBox r
  have hf (η) : Measurable (f η) := by
    unfold f ampBox
    exact ((kernel_cont (vz z) w η).stronglyMeasurable.integral_prod_right
      (ν := Measure.pi fun _ : Fin r => (ampLaw : Measure ℝ))).measurable
  have he (y) : ‖Br z r w y‖ₑ ≤ ENNReal.ofReal ((2:ℝ)^r)⁻¹ * ∑ η, ‖f η y‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs]
    simp_rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Br, avgAll, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^r), ← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rfl
  refine (lintegral_mono he).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun x _ => (hf x).enorm)]
  refine (mul_le_mul_right (Finset.sum_le_sum (fun η _ => mix_tail hv hv' w hw' η)) _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel (by positivity)
      (by finiteness), one_mul]

end LargeHT
end SqueezeSense

namespace SqueezeSense
namespace LargeHT

private theorem disk_factor (r : ℕ) :
    (volume (ball (0 : E2) (15*(r:ℝ)/8))) ^ ((1:ℝ)/2) =
      ENNReal.ofReal (15*(r:ℝ)/8 * Real.sqrt Real.pi) := by
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast_mul, ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le (by norm_num),
    ← Real.sqrt_eq_rpow, ENNReal.ofReal_mul (by positivity)]
  norm_num

private theorem disk_inner (z : ℝ) (hz : 1 ≤ z) {r : ℕ} (w : Fin r → E2)
    (h2 : eLpNorm (Br z r w) 2 volume ≤
      ENNReal.ofReal ((0.91:ℝ)^r * Real.sqrt (5/(2*Real.pi)) * z)) :
    (∫⁻ y in ball (0 : E2) (15*(r:ℝ)/8), ‖Br z r w y‖ₑ) ≤
      ENNReal.ofReal (3 * z * r * (0.91:ℝ)^r) := by
  have hz0 : 0 < z := by linarith
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
    (br_meas z w).aestronglyMeasurable).trans ?_
  rw [Measure.restrict_apply_univ,
    show 1 / (1:ENNReal).toReal - 1/(2:ENNReal).toReal = (1:ℝ)/2 by norm_num,
    disk_factor]
  refine (mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h2) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : Real.sqrt (5/(2*Real.pi)) * Real.sqrt Real.pi ≤ 8/5 := by
    rw [← Real.sqrt_mul (by positivity), show 5/(2*Real.pi)*Real.pi = 5/2 by field_simp]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ z * r * (0.91:ℝ)^r by positivity)]

private theorem tail_numeric {r : ℕ} (hr : 6 ≤ r) :
    5 * Real.exp (-(9/16)*(r:ℝ)^2) ≤ Real.exp (-(r:ℝ)^2 / 2) := by
  have hs : (6:ℝ) ≤ r := by exact_mod_cast hr
  have h : 5 ≤ Real.exp ((r:ℝ)^2 / 16) := by
    have he : 5 ≤ Real.exp (1+1) := by
      rw [Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    exact he.trans (Real.exp_le_exp.mpr (by nlinarith))
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  ring_nf

end LargeHT
open LargeHT

/-- Convert the Fourier L² estimate to the stated L¹ bound. In the disk
use Cauchy–Schwarz, outside inflate the variance by five. The small
dimensions use the uniform overlap estimate directly. -/
theorem large_ht (h43 : L43) (h2 : ∀ (z : ℝ), 1 ≤ z → ∀ (r : ℕ) (w : Fin r → E2),
    eLpNorm (Br z r w) 2 volume ≤ ENNReal.ofReal ((0.91:ℝ)^r * Real.sqrt (5/(2*Real.pi)) * z)) :
    L42 := by
  intro z hz r w hw' hr
  have hz0 : 0 < z := by linarith
  by_cases h6 : 6 ≤ r
  · rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_add_compl _
        (measurableSet_ball (x := (0 : E2)) (ε := 15*(r:ℝ)/8)),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (disk_inner z hz w (h2 z hz r w))
      ((br_tail z hz w hw').trans (ENNReal.ofReal_le_ofReal (tail_numeric h6)))
  · refine (h43 z hz r w hw' (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (Real.exp_le_one_iff.mpr (by have := Real.exp_pos (-45*z^2/2); linarith)).trans ?_
    have hpow : (1:ℝ)/2 ≤ (0.91:ℝ)^r :=
      le_trans (by norm_num : (1:ℝ)/2 ≤ (0.91:ℝ)^5)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
    refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    calc
      (1:ℝ) ≤ 3 * 1 * 2 * (1/2) := by norm_num
      _ ≤ _ := by gcongr

end SqueezeSense
end

-- BrPhase
section
open MeasureTheory
open scoped Real RealInnerProductSpace

namespace SqueezeSense.BrPhase
noncomputable def wave (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)
lemma wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
lemma wave_add (t u : ℝ) : wave (t + u) = wave t * wave u := by
  rw [wave, wave, wave, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma wave_sub (t : ℝ) :
    wave t - wave (-t) = ((Real.sin t : ℂ) * Complex.I) * 2 := by
  simp only [wave, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring
lemma wave_sum {r : ℕ} (f : Fin r → ℝ) : wave (∑ i, f i) = ∏ i, wave (f i) := by
  simp only [wave, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

noncomputable def aWave (t : ℝ) (η : Bool) : ℂ :=
  ∫ b, wave (sgn η * (b * t)) ∂(ampLaw : Measure ℝ)

private lemma aw_diff (t : ℝ) : aWave t false - aWave t true =
    ((↑(∫ b, Real.sin (b*t) ∂(ampLaw : Measure ℝ)) : ℂ) * Complex.I) * 2 := by
  have hi (η : Bool) : Integrable (fun b => wave (sgn η * (b*t))) (ampLaw : Measure ℝ) := by
    have hc : Continuous (fun b : ℝ => wave (sgn η * (b*t))) := by unfold wave; fun_prop
    exact hc.integrableOn_Icc
  unfold aWave
  rw [← integral_sub (hi _) (hi _), ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  simpa [sgn] using wave_sub (b*t)

lemma aw_bound (h : ∀ t : ℝ, |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ))
    (t : ℝ) : ‖∑ η : Bool, (sgn η : ℂ) * aWave t η‖ ≤ 2 * (0.91:ℝ) := by
  have he : (∑ η : Bool, (sgn η : ℂ) * aWave t η) = aWave t false - aWave t true := by
    simp [sgn]; ring
  rw [he, aw_diff]
  simpa [norm_mul, Real.norm_eq_abs, mul_comm] using (mul_le_mul_of_nonneg_left (h t) (by norm_num : (0:ℝ) ≤ 2))

noncomputable def phase (x ξ : E2) : ℂ := wave (-2*Real.pi*⟪x,ξ⟫)
noncomputable def shift {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool) (β : Fin r → ℝ) : E2 :=
  ∑ j, (sgn (η j) * β j) • w j

lemma phase_shift {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool) (ξ : E2) :
    (∫ β, phase (shift w η β) ξ ∂ampBox r) =
      ∏ i, aWave (-2*Real.pi*⟪w i,ξ⟫) (η i) := by
  let f := fun i b => wave (sgn (η i) * (b * (-2*Real.pi*⟪w i,ξ⟫)))
  have he (β : Fin r → ℝ) : phase (shift w η β) ξ = ∏ i, f i (β i) := by
    rw [phase, shift, sum_inner, Finset.mul_sum, wave_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [f]
    rw [real_inner_smul_left]
    congr 1
    ring
  simp_rw [he]
  exact integral_fintype_prod_eq_prod (E := fun _ : Fin r => ℝ)
    (μ := fun _ => (ampLaw : Measure ℝ)) f

lemma sign_prod {r : ℕ} (η : Fin r → Bool) :
    (-1 : ℂ)^hw η = ∏ i, (sgn (η i) : ℂ) := by
  have he (i : Fin r) : (sgn (η i) : ℂ) = if η i then (-1:ℂ) else 1 := by
    cases hi : η i <;> simp [sgn]
  simp_rw [he, ← Finset.prod_filter, Finset.prod_const]
  rfl

lemma weighted_phase_bound
    (h : ∀ t : ℝ, |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ))
    (r : ℕ) (w : Fin r → E2) (ξ : E2) :
    ‖(∑ η : Fin r → Bool, (-1 : ℂ) ^ hw η * (∫ β, phase (shift w η β) ξ ∂ampBox r)) /
        (2:ℂ)^r‖ ≤ (0.91:ℝ)^r := by
  simp_rw [phase_shift, sign_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Bool)
    (fun i η => (sgn η : ℂ) * aWave (-2*Real.pi*⟪w i,ξ⟫) η), norm_div, norm_pow]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [div_le_iff₀ (by positivity), norm_prod]
  calc
    _ ≤ ∏ _ : Fin r, (2 * (0.91:ℝ)) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => aw_bound h _)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_comm]

end SqueezeSense.BrPhase
end

-- BrGaussian
section
open MeasureTheory
open scoped FourierTransform Real RealInnerProductSpace
namespace SqueezeSense.BrPhase

lemma phaseFourier (f : E2 → ℂ) (ξ : E2) :
    𝓕 f ξ = ∫ y, phase y ξ * f y := by
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ E2) f ξ = _
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  rfl

lemma phase_norm (y ξ : E2) : ‖phase y ξ‖ = 1 := wave_norm _
lemma phase_continuous (ξ : E2) : Continuous (fun y => phase y ξ) := by
  unfold phase wave
  fun_prop

lemma shift_continuous {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool) : Continuous (shift w η) := by
  unfold shift
  fun_prop

lemma gaussFourier (v : ℝ) (hv : 0 < v) (ξ : E2) :
    𝓕 (fun y : E2 => (g2 0 v y : ℂ)) ξ =
      ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖^2)) := by
  let b : ℂ := ↑((2*v)⁻¹)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have he (x : E2) : (g2 0 v x : ℂ) =
      ↑((2*Real.pi*v)⁻¹) * Complex.exp (-b * ↑‖x‖^2) := by
    simp only [g2, sub_zero, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    unfold b
    push_cast
    ring_nf
  simp_rw [he]
  rw [phaseFourier]
  simp_rw [mul_left_comm (phase _ _) (↑((2*Real.pi*v)⁻¹) : ℂ)]
  rw [integral_const_mul, ← phaseFourier, fourier_gaussian_innerProductSpace hb,
    Complex.ofReal_exp]
  have hdim : ((Module.finrank ℝ E2 : ℂ) / 2) = 1 := by
    simp [E2, finrank_euclideanSpace]
  rw [hdim, Complex.cpow_one, ← mul_assoc]
  have hx : ((↑((2*Real.pi*v)⁻¹)) : ℂ) * (↑Real.pi / b) = 1 := by
    have hv' : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have hp' : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    unfold b
    push_cast
    field_simp
  rw [hx, one_mul]
  congr 1
  unfold b
  push_cast
  rw [div_inv_eq_mul]
  ring

lemma phase_gauss (μ : E2) (v : ℝ) (hv : 0 < v) (ξ : E2) :
    (∫ y, phase y ξ * (g2 μ v y : ℂ)) =
      phase μ ξ * ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖ ^ 2)) := by
  rw [← gaussFourier _ hv, phaseFourier, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun y => phase y ξ * (g2 μ v y : ℂ)) μ]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [phase, inner_add_left, mul_add, wave_add, g2, add_sub_cancel_right, sub_zero]
  ring

lemma gauss_norm_one (μ : E2) (v : ℝ) (hv : 0 < v) :
    (∫ y, ‖g2 μ v y‖) = 1 := by
  have he (y : E2) : ‖g2 μ v y‖ = g2 μ v y := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold g2; positivity)]
  have hc : Continuous (g2 μ v) := by unfold g2; fun_prop
  simp_rw [he]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y =>
    show 0 ≤ g2 μ v y by unfold g2; positivity) hc.aestronglyMeasurable]
  simpa only [intE2, ENNReal.toReal_one] using congrArg ENNReal.toReal (gauss_total μ v hv)

lemma gi (μ : E2) (v : ℝ) (hv : 0 < v) : Integrable (g2 μ v) volume := by
  have hc : Continuous (g2 μ v) := by unfold g2; fun_prop
  by_contra h
  have hx := integral_undef (mt (integrable_norm_iff hc.aestronglyMeasurable).mp h)
  rw [gauss_norm_one μ v hv] at hx
  exact one_ne_zero hx
end SqueezeSense.BrPhase
end

-- BrFourier
section
open MeasureTheory
open scoped FourierTransform Real RealInnerProductSpace

namespace SqueezeSense
namespace BrPhase

variable {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool)

local instance ib (n : ℕ) : IsProbabilityMeasure (ampBox n) := by unfold ampBox; infer_instance

private theorem v_pos {z : ℝ} (hz : 1 ≤ z) : 0 < vz z := by
  have : 0 < z := by linarith
  unfold vz
  positivity

private theorem cp (v : ℝ) :
    Continuous (fun p : (Fin r → ℝ) × E2 => g2 (shift w η p.1) v p.2) := by
  have hs := shift_continuous w η
  unfold g2
  fun_prop

private theorem ip (v : ℝ) (hv : 0 < v) :
    Integrable (fun p : (Fin r → ℝ) × E2 => g2 (shift w η p.1) v p.2)
      ((ampBox r).prod volume) := by
  apply (integrable_prod_iff (cp w η v).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun β => gi (shift w η β) v hv), ?_⟩
  simp_rw [gauss_norm_one _ v hv]
  exact integrable_const _

noncomputable def mix (v : ℝ) (y : E2) :=
  ∫ β, g2 (shift w η β) v y ∂ampBox r

lemma mixI (v : ℝ) (hv : 0 < v) : Integrable (mix w η v) volume :=
  (ip w η v hv).integral_prod_right

lemma mixC (v : ℝ) (hv : 0 < v) : Continuous (mix w η v) := by
  unfold mix
  have hβ (β : Fin r → ℝ) : Continuous (fun y => g2 (shift w η β) v y) := by
    unfold g2
    fun_prop
  have hy (y : E2) : Continuous (fun β => g2 (shift w η β) v y) := by
    have h := shift_continuous w η
    unfold g2
    fun_prop
  refine continuous_of_dominated (F := fun y β => g2 (shift w η β) v y) (μ := ampBox r)
    (bound := fun _ => (2*Real.pi*v)⁻¹)
    (fun x => (hy x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun β => ?_) (integrable_const _)
    (ae_of_all _ hβ)
  change ‖g2 (shift w η β) v x‖ ≤ (2*Real.pi*v)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g2 (shift w η β) v x by unfold g2; positivity)]
  unfold g2
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

private lemma mix_fourier (v : ℝ) (hv : 0 < v) (ξ : E2) :
    (∫ y, phase y ξ * (mix w η v y : ℂ)) =
      (∫ β, phase (shift w η β) ξ ∂ampBox r) * ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖ ^ 2)) := by
  let f := fun (β : Fin r → ℝ) (y : E2) => phase y ξ * (g2 (shift w η β) v y : ℂ)
  have hf : Integrable (Function.uncurry f) ((ampBox r).prod volume) := by
    have hc : Continuous (Function.uncurry f) :=
      ((phase_continuous ξ).comp continuous_snd).mul (Complex.continuous_ofReal.comp (cp w η v))
    apply (ip w η v hv).mono hc.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      simp only [Function.uncurry, f, norm_mul, phase_norm, one_mul, Complex.norm_real, le_refl]
  have hh (β : Fin r → ℝ) : (∫ y, f β y) =
      phase (shift w η β) ξ * ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖ ^ 2)) :=
    phase_gauss _ v hv ξ
  have he (y : E2) : phase y ξ * (mix w η v y : ℂ) =
      ∫ β, f β y ∂ampBox r := by
    unfold mix f
    rw [integral_const_mul, integral_complex_ofReal]
  simp_rw [he]
  rw [← integral_integral_swap hf]
  simp_rw [hh]
  rw [integral_mul_const]

lemma mix_fourier_sum (v : ℝ) (hv : 0 < v) (w : Fin r → E2) (ξ : E2) :
    (∫ y, phase y ξ * (∑ η : Fin r → Bool, (-1:ℂ)^hw η * ↑(mix w η v y))) =
      (∑ η : Fin r → Bool, (-1 : ℂ) ^ hw η * (∫ β, phase (shift w η β) ξ ∂ampBox r)) *
        ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖ ^ 2)) := by
  have hi (η : Fin r → Bool) :
      Integrable (fun y => phase y ξ * (mix w η v y : ℂ)) volume := by
    apply (mixI w η v hv).mono
      ((phase_continuous ξ).mul (Complex.continuous_ofReal.comp (mixC w η v hv))).aestronglyMeasurable
    exact ae_of_all _ fun y => by simp [phase_norm]
  simp_rw [Finset.mul_sum, mul_left_comm (phase _ _) ((-1 : ℂ) ^ _)]
  rw [integral_finsetSum _ (fun η _ => (hi η).const_mul ((-1:ℂ)^hw η)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [integral_const_mul, mix_fourier w η v hv, ← mul_assoc]

end BrPhase
open BrPhase

theorem br_integrable (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) :
    Integrable (Br z r w) volume := by
  exact (integrable_finsetSum Finset.univ (fun η _ =>
    (mixI w η (vz z) (v_pos hz)).const_mul ((-1:ℝ) ^ hw η))).div_const (2 ^ r)

theorem br_continuous (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) :
    Continuous (Br z r w) := by
  exact (continuous_finsetSum Finset.univ (fun η _ =>
    (mixC w η (vz z) (v_pos hz)).const_mul ((-1:ℝ) ^ hw η))).div_const (2 ^ r)

theorem br_fourier_bound
    (h : ∀ t : ℝ, |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ))
    (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) (ξ : E2) :
    ‖𝓕 (fun x : E2 => (Br z r w x : ℂ)) ξ‖ ≤
      (0.91:ℝ)^r * Real.exp (-(2 * Real.pi ^ 2 * vz z) * ‖ξ‖^2) := by
  have he (x : E2) : (Br z r w x : ℂ) =
      (∑ η : Fin r → Bool, (-1:ℂ)^hw η * ↑(mix w η (vz z) x)) / (2:ℂ)^r := by
    unfold Br avgAll
    push_cast
    rfl
  rw [phaseFourier]
  simp_rw [he, ← mul_div_assoc]
  rw [integral_div, mix_fourier_sum (vz z) (v_pos hz), mul_div_right_comm, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (weighted_phase_bound h r w ξ) (Real.exp_pos _).le

end SqueezeSense
end

-- SineAmp
section
open MeasureTheory Real
namespace SqueezeSense

/-- A quadratic upper bound on sinc near the origin. -/
private lemma amp_sinc_short (t : ℝ) (ht : 0 < t) (hu : t ≤ 1.5) :
    sin (t/2) / (t/2) ≤ 1 - 0.04*t^2 := by
  have h := (abs_le.mp (sin_bound (x := t/2) (by rw [abs_of_pos (by positivity)]; linarith))).2
  rw [abs_of_pos (by positivity)] at h
  have hpow : t^2 ≤ (1.5:ℝ)^2 := by gcongr
  rw [div_le_iff₀ (by positivity)]
  linarith only [h, mul_le_mul_of_nonneg_right hpow (show 0 ≤ t^3 by positivity),
    show 0 ≤ t^3 by positivity]

/-- For larger arguments the ratio sin x / x decreases up to π by concavity. -/
private lemma amp_sinc_long (x : ℝ) (hx : 0.75 ≤ x) :
    |sin x / x| ≤ (0.91:ℝ) := by
  have hp : 0 < x := by linarith
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  by_cases hx' : x ≤ π
  · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hp.le hx')]
    let a := (0.75:ℝ)/x
    have ha : 0 < a := by unfold a; positivity
    have h1 : a ≤ 1 := by unfold a; rw [div_le_iff₀ hp]; linarith
    have hax : a*x = 0.75 := div_mul_cancel₀ _ hp.ne'
    have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
      ⟨hp.le, hx'⟩ (sub_nonneg.mpr h1) ha.le (by ring : 1-a+a=1)
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, hax] at h
    have hs := amp_sinc_short 1.5 (by norm_num) (by norm_num)
    rw [div_le_iff₀ (by norm_num), show (1.5:ℝ)/2 = 0.75 by norm_num] at hs
    exact le_of_mul_le_mul_left (by linarith only [h, hax, hs]) ha
  · linarith [abs_sin_le_one x, pi_gt_three]

private lemma amp_sine_middle (t : ℝ) (hl : 0.9 ≤ t) (hu : t ≤ 1.5) :
    sin t ≤ 1 - 0.47 * (1.57 - t)^2 := by
  have hp : 0 ≤ π/2-t := by linarith [pi_gt_d2]
  have hq : π/2-t ≤ 0.7 := by linarith [pi_lt_d2]
  have hcos := (abs_le.mp (cos_bound (x := π/2 - t) (by rw [abs_of_nonneg hp]; linarith))).2
  rw [abs_of_nonneg hp, cos_pi_div_two_sub] at hcos
  have h2 : (π/2-t)^2 ≤ (0.7:ℝ)^2 := by gcongr
  have hs : (1.57-t)^2 ≤ (π/2-t)^2 := by gcongr <;> linarith [pi_gt_d2]
  linarith only [hcos, hs, mul_le_mul_of_nonneg_right h2 (sq_nonneg (π/2-t)), sq_nonneg (π/2-t)]

private lemma amp_product_bound (t : ℝ) (ht : 0 < t) :
    |sin t * (sin (t/2) / (t/2))| ≤ (0.91:ℝ) := by
  rw [abs_mul]
  by_cases hbig : 1.5 ≤ t
  · exact (mul_le_mul (abs_sin_le_one t) (amp_sinc_long _ (by linarith))
      (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hu : t ≤ 1.5 := le_of_not_ge hbig
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.le (by linarith [pi_gt_three])
  have hx := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t/2 by positivity) (by linarith [pi_gt_three])
  rw [abs_of_nonneg hs, abs_of_nonneg (div_nonneg hx (by positivity))]
  by_cases hsmall : t ≤ 0.9
  · have h1 := (div_le_iff₀ (by positivity : 0 < t/2)).mpr
      (show sin (t/2) ≤ 1 * (t/2) from by rw [one_mul]; exact sin_le (by positivity))
    exact (mul_le_of_le_one_right hs h1).trans ((sin_le ht.le).trans (by linarith))
  refine (mul_le_mul (amp_sine_middle t (by linarith) hu) (amp_sinc_short t ht hu)
    (div_nonneg hx (by positivity)) (hs.trans (amp_sine_middle t (by linarith) hu))).trans ?_
  have ht2 : t^2 ≤ (1.5:ℝ)^2 := by gcongr
  have hq : 0.42 ≤ 0.47 * (1 - 0.04*t^2) := by linarith
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (1.57-t)),
    sq_nonneg (0.46*t-0.42*1.57)]

private lemma sine_amp_pos (t : ℝ) (ht : 0 < t) :
    |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ) := by
  change |∫ b in Set.Icc (1/2 : ℝ) (3/2), Real.sin (b*t)| ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (1/2:ℝ) ≤ 3/2), intervalIntegral.integral_comp_mul_right Real.sin ht.ne',
    integral_sin, Real.cos_sub_cos, smul_eq_mul,
    show ((1/2:ℝ)*t + 3/2*t)/2 = t by ring,
    show ((1/2:ℝ)*t - 3/2*t)/2 = -(t/2) by ring, Real.sin_neg]
  convert amp_product_bound t ht using 2
  ring

theorem sine_amp (t : ℝ) : |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ) := by
  rcases lt_trichotomy t 0 with h | h | h
  · simpa only [mul_neg, Real.sin_neg, integral_neg, abs_neg] using sine_amp_pos (-t) (by linarith)
  · subst t
    norm_num
  · exact sine_amp_pos t h

end SqueezeSense
end

-- FourierEnergy
section
open MeasureTheory FourierTransform
namespace SqueezeSense

private theorem int_exp_norm (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : E2 => Real.exp (-a * ‖x‖^2)) volume := by
  by_contra h
  have h0 := integral_undef h
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha] at h0
  exact (ne_of_gt (by positivity)) h0

/-- Fourier inversion and integral duality on the real plane.
Only an integrable Gaussian upper bound on the Fourier transform is needed. -/
theorem gaussian_fourier_energy (f : E2 → ℝ) (hi : Integrable f volume)
    (hc : Continuous f) (a C : ℝ) (ha : 0 < a)
    (h : ∀ ξ : E2, ‖𝓕 (fun x : E2 => (f x : ℂ)) ξ‖ ≤ C * Real.exp (-a * ‖ξ‖^2)) :
    (∫⁻ y, ENNReal.ofReal (f y ^ 2)) ≤ ENNReal.ofReal (C^2 * (Real.pi / (2*a))) := by
  let F := fun x => (f x : ℂ)
  have hf : Integrable F volume := hi.ofReal
  have hcf : Continuous F := Complex.continuous_ofReal.comp hc
  have hcont : Continuous (𝓕 F) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hft : Integrable (𝓕 F) volume :=
    ((int_exp_norm a ha).const_mul C).mono' hcont.aestronglyMeasurable (ae_of_all _ h)
  have inv := hcf.fourierInv_fourier_eq hf hft
  have hb (x : E2) : ‖f x‖ ≤ ∫ y, ‖𝓕 F y‖ := by
    rw [← Complex.norm_real]
    change ‖F x‖ ≤ _
    nth_rw 1 [← inv, Real.fourierInv_eq_fourier_neg]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ E2) (𝓕 F) (-x)
  have hs : Integrable (fun x => f x ^ 2) volume := by
    simpa only [sq] using hi.bdd_mul hi.aestronglyMeasurable (ae_of_all _ hb)
  have hswap : (∫ x, 𝓕 F x * 𝓕 F (-x)) = ∫ x, F x * F x := by
    have sw : (∫ x, 𝓕 F x • 𝓕 F (-x)) = ∫ x, F x • 𝓕 (fun x => 𝓕 F (-x)) x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E2)
        Real.continuous_fourierChar continuous_inner hf hft.comp_neg
    rw [← Real.fourierInv_eq_fourier_comp_neg, inv] at sw
    exact sw
  have hmajor := (int_exp_norm (2*a) (by positivity)).const_mul (C^2)
  have hbound : ∀ x, ‖𝓕 F x * 𝓕 F (-x)‖ ≤ C ^ 2 * Real.exp (-(2*a) * ‖x‖^2) := by
    intro x
    rw [norm_mul]
    refine (mul_le_mul (h x) (h (-x)) (norm_nonneg _) ((norm_nonneg _).trans (h x))).trans ?_
    rw [norm_neg, mul_mul_mul_comm, ← Real.exp_add, ← sq]
    apply le_of_eq
    ring_nf
  have he := norm_integral_le_of_norm_le hmajor (ae_of_all _ hbound)
  rw [hswap, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)] at he
  have hf2 : (∫ x, F x * F x) = Complex.ofReal (∫ x, f x ^ 2) := by
    rw [← integral_complex_ofReal]
    simp only [sq, F, Complex.ofReal_mul]
  have hn : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  rw [hf2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at he
  norm_num [E2, finrank_euclideanSpace] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal he

theorem br_l2_of_fourier (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2)
    (hi : Integrable (Br z r w) volume) (hc : Continuous (Br z r w))
    (h : ∀ ξ : E2, ‖𝓕 (fun x : E2 => (Br z r w x : ℂ)) ξ‖ ≤
      (0.91:ℝ)^r * Real.exp (-(2 * Real.pi ^ 2 * vz z) * ‖ξ‖^2)) :
    eLpNorm (Br z r w) 2 volume ≤
      ENNReal.ofReal ((0.91:ℝ)^r * Real.sqrt (5/(2*Real.pi)) * z) := by
  have hz0 : 0 < z := by linarith
  have ha : 0 < 2 * Real.pi ^ 2 * vz z := by unfold vz; positivity
  have hh := gaussian_fourier_energy (Br z r w) hi hc _ _ ha h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
  have hsq (f : E2 → ℝ) :
      eLpNorm f 2 volume ^ 2 = ∫⁻ y, ENNReal.ofReal (f y ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
    norm_num only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hsq]
  refine hh.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  unfold vz
  field_simp
  ring
end SqueezeSense
end

-- PairGauss
section
namespace SqueezeSense
open MeasureTheory

private lemma gauss_prod_center (z : ℝ) (u v y : E2) :
    g2 u (vz z) y * g2 v (vz z) y =
      Real.exp (-(5 / 2) * z ^ 2 * ‖u-v‖^2) *
        (g2 ((1/2:ℝ) • (u+v)) (vz z) y)^2 := by
  have he (x : E2) : -(‖y - x‖ ^ 2) / (2 * vz z) =
      -5 * z^2 * ‖y-x‖^2 := by
    rw [vz, div_eq_mul_inv, mul_inv, one_div, inv_inv]
    ring
  unfold g2
  simp only [he]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    mul_left_comm (Real.exp _), ← Real.exp_add, ← pow_two]
  congr 2
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  ring

private lemma abs_pair_real {P Q R δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : 2*δ*R^2 ≤ P*Q) :
    |P-Q|/2 + 2*δ*R ≤ ((1+δ)/2)*(P+Q) := by
  have h₁ : 4*δ*R ≤ δ*P+2*Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*P-2*Q)]
  have h₂ : 4*δ*R ≤ δ*Q+2*P := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*Q-2*P)]
  rcases le_total P Q with h' | h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    linarith [mul_nonneg hδ hP]
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith [mul_nonneg hδ hQ]

private lemma gauss_int (μ : E2) (z : ℝ) (hz : 1 ≤ z) :
    Integrable (g2 μ (vz z)) volume ∧ (∫ y, g2 μ (vz z) y) = 1 := by
  have hn : ∀ y, 0 ≤ g2 μ (vz z) y := fun y => by unfold g2 vz; positivity
  have hz0 : 0 < z := by linarith
  have h := gauss_total μ (vz z) (by unfold vz; positivity)
  have hi : Integrable (g2 μ (vz z)) volume := by
    refine ⟨(show Continuous (g2 μ (vz z)) from by unfold g2; fun_prop).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal (hn _)]
    exact lt_of_eq_of_lt h ENNReal.one_lt_top
  exact ⟨hi, ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ hn)).trans h)⟩

/-- Gaussian overlap via a pointwise majorant involving the midpoint density. -/
theorem gauss_pair_l1 (z : ℝ) (hz : 1 ≤ z) (u v : E2) (D : ℝ) (h : ‖u - v‖ ^ 2 ≤ D) :
    (∫⁻ y, ENNReal.ofReal (|g2 u (vz z) y - g2 v (vz z) y| / 2)) ≤
      ENNReal.ofReal (1 - Real.exp (-(5 / 2) * z^2 * D) / 2) := by
  let δ := Real.exp (-(5 / 2) * z^2 * D) / 2
  let m := (1/2:ℝ) • (u+v)
  let P := g2 u (vz z)
  let Q := g2 v (vz z)
  let R := g2 m (vz z)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have ha (y : E2) : |P y-Q y|/2 + 2*δ*R y ≤ ((1+δ)/2)*(P y+Q y) := by
    refine abs_pair_real (by unfold P g2 vz; positivity) (by unfold Q g2 vz; positivity)
      (by unfold R g2 vz; positivity) hδ ?_
    dsimp only [P,Q,R,m,δ]
    rw [gauss_prod_center, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left h (by nlinarith [sq_nonneg z])
  obtain ⟨hP,hu⟩ := gauss_int u z hz
  obtain ⟨hQ,hv⟩ := gauss_int v z hz
  obtain ⟨hR,hm⟩ := gauss_int m z hz
  have hd : Integrable (fun y => |P y - Q y|/2) volume := (hP.sub hQ).abs.div_const _
  have hg := integral_mono (hd.add (hR.const_mul (2*δ)))
    ((hP.add hQ).const_mul ((1+δ)/2)) ha
  simp only [Pi.add_apply] at hg
  rw [integral_add hd (hR.const_mul _), integral_const_mul, hm, integral_const_mul,
    integral_add hP hQ, hu,hv] at hg
  rw [← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ (fun y => by
    change 0 ≤ |P y-Q y|/2
    positivity))]
  apply ENNReal.ofReal_le_ofReal
  change (∫ y, |P y-Q y|/2) ≤ 1-δ
  linarith only [hg]

end SqueezeSense
end

-- CoeffPair
section
open MeasureTheory

namespace SqueezeSense
namespace WalshPair

variable {t : ℕ}

def flip (i : Fin t) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun x := fun j => if j = i then !(x j) else x j
  invFun x := fun j => if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

@[simp] lemma flip_eq (i : Fin t) (x : Fin t → Bool) : flip i x i = !(x i) := by simp [flip]
lemma flip_ne {i j : Fin t} (x : Fin t → Bool) (h : j ≠ i) : flip i x j = x j := by simp [flip,h]

lemma sign_flip (s : Fin t → Bool) (i : Fin t) (hi : s i = true) (x : Fin t → Bool) :
    walshSign (flip i x) s = -walshSign x s := by
  simp only [walshSign_product]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _
    (fun j => if s j then sgn (x j) else 1) (Finset.mem_univ i)]
  have he := Finset.prod_congr (s₁ := Finset.univ.erase i) (s₂ := Finset.univ.erase i)
    (f := fun j => if s j then sgn (flip i x j) else 1)
    (g := fun j => if s j then sgn (x j) else 1) rfl
    (fun j hj => by rw [flip_ne x (Finset.mem_erase.mp hj).1])
  rw [he, flip_eq]
  cases hx : x i <;> simp [hi, sgn]

lemma paired_bound (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (y : E2) :
    |walsh f s y| ≤ avgAll (fun x => |f x y - f (flip i x) y| / 2) := by
  have he (x : Fin t → Bool) :
      walshSign x s * f x y + walshSign (flip i x) s * f (flip i x) y =
      walshSign x s * (f x y - f (flip i x) y) := by rw [sign_flip s i hi x]; ring
  have hu : ∑ x, walshSign x s * f x y =
      (∑ x, walshSign x s * (f x y - f (flip i x) y)) / 2 := by
    simp_rw [← he, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (flip i) (fun x => walshSign x s * f x y)]
    ring
  unfold walsh avgAll
  rw [hu, abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : (0:ℝ) < 2^t), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro x _
  rw [abs_mul, show |walshSign x s| = 1 by unfold walshSign; split <;> norm_num, one_mul]

theorem paired_l1 (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (hf : ∀ x, Measurable (f x)) (C : ENNReal)
    (hC : ∀ x, (∫⁻ y, ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) ≤ C) :
    eLpNorm (walsh f s) 1 volume ≤ C := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_eq_ofReal_abs]
  refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (paired_bound s i hi f y)) ?_
  unfold avgAll
  have hpos (y : E2) (x : Fin t → Bool) (_ : x ∈ Finset.univ) : 0 ≤ |f x y - f (flip i x) y| / 2 := by positivity
  simp_rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^t),
    ENNReal.ofReal_sum_of_nonneg (hpos _), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum (f := fun x y => ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) _ (fun x _ => (((hf x).sub (hf (flip i x))).abs.div_const 2).ennreal_ofReal)]
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => hC x) _) ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

theorem flip_diff {M : Type} [AddCommGroup M] (i : Fin t) (x : Fin t → Bool)
    (g : Fin t → Bool → M) :
    (∑ j, g j (x j)) - (∑ j, g j (flip i x j)) = g i (x i) - g i (!(x i)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), flip_eq]
  intro j _ hj
  rw [flip_ne x hj, sub_self]

end WalshPair
end SqueezeSense
end

-- HTUniform
section
open MeasureTheory

namespace SqueezeSense
namespace WalshPair

variable {r : ℕ}

theorem sign_all (x : Fin r → Bool) : walshSign x (fun _ => true) = (-1:ℝ) ^ hw x := by
  rw [walshSign_product]
  simp only [if_true, sgn, ← Finset.prod_filter, Finset.prod_const, hw]

noncomputable def ht_center (w : Fin r → E2) (x : Fin r → Bool) (β : Fin r → ℝ) : E2 :=
  ∑ j, (sgn (x j) * β j) • w j

noncomputable def ht_dens (z : ℝ) (w : Fin r → E2) (x : Fin r → Bool) (y : E2) (β : Fin r → ℝ) : ℝ :=
  g2 (ht_center w x β) (vz z) y

noncomputable def ht_mixture (z : ℝ) (w : Fin r → E2) (x : Fin r → Bool) (y : E2) : ℝ :=
  ∫ β, ht_dens z w x y β ∂(ampBox r)

lemma br_eq_walsh (z : ℝ) (w : Fin r → E2) :
    Br z r w = walsh (ht_mixture z w) (fun _ => true) := by
  funext y
  simp only [Br, walsh, ht_mixture, ht_dens, ht_center, sign_all]

lemma ht_dens_cont (z : ℝ) (w : Fin r → E2) (x : Fin r → Bool) :
    Continuous (Function.uncurry (ht_dens z w x)) := by
  unfold Function.uncurry ht_dens g2 ht_center
  fun_prop

lemma ht_dens_int (z : ℝ) (w : Fin r → E2) (x : Fin r → Bool) (y : E2) :
    Integrable (ht_dens z w x y) (ampBox r) := by
  have : IsProbabilityMeasure (ampBox r) := by unfold ampBox; infer_instance
  have hc : Continuous (ht_dens z w x y) := by unfold ht_dens g2 ht_center; fun_prop
  apply Integrable.of_bound hc.aestronglyMeasurable (2 * Real.pi * vz z)⁻¹
  refine ae_of_all _ fun β => ?_
  have hn : 0 ≤ ht_dens z w x y β := by unfold ht_dens g2 vz; positivity
  rw [Real.norm_of_nonneg hn, ht_dens, g2]
  exact mul_le_of_le_one_right (by unfold vz; positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by unfold vz; positivity)))

lemma ht_flip_sq (w : Fin r → E2) (hw : ∀ j, ‖w j‖ ≤ 1) (i : Fin r) (x : Fin r → Bool)
    (β : Fin r → ℝ) (hβ : β i ∈ Set.Icc (1/2:ℝ) (3/2)) :
    ‖ht_center w x β - ht_center w (flip i x) β‖^2 ≤ 9 := by
  unfold ht_center
  rw [flip_diff i x (fun j b => (sgn b * β j) • w j), ← sub_smul,
    norm_smul, Real.norm_eq_abs]
  have hle : |sgn (x i) * β i - sgn (!(x i)) * β i| ≤ 3 := by
    cases hx : x i <;> simp [sgn,abs_le] <;> constructor <;> linarith [hβ.1,hβ.2]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul hle (hw i) (norm_nonneg _) (by norm_num)) 2).trans (by norm_num)

lemma ht_pair_int (z : ℝ) (hz : 1 ≤ z) (w : Fin r → E2) (hw : ∀ j, ‖w j‖ ≤ 1)
    (i : Fin r) (x : Fin r → Bool) :
    (∫⁻ y, ENNReal.ofReal (|ht_mixture z w x y - ht_mixture z w (flip i x) y|/2)) ≤
      ENNReal.ofReal (1 - Real.exp (-(5 / 2) * z^2 * 9) / 2) := by
  have : IsProbabilityMeasure (ampBox r) := by unfold ampBox; infer_instance
  let d := fun y β => |ht_dens z w x y β - ht_dens z w (flip i x) y β|/2
  have hdc : Continuous (Function.uncurry d) := by
    exact ((ht_dens_cont z w x).sub (ht_dens_cont z w (flip i x))).abs.div_const 2
  have hi (y : E2) : Integrable (d y) (ampBox r) :=
    ((ht_dens_int z w x y).sub (ht_dens_int z w (flip i x) y)).abs.div_const 2
  have he (y : E2) :
      ENNReal.ofReal (|ht_mixture z w x y - ht_mixture z w (flip i x) y|/2) ≤
        ∫⁻ β, ENNReal.ofReal (d y β) ∂(ampBox r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi y) (ae_of_all _ fun β => by
      change 0 ≤ d y β
      unfold d
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold ht_mixture d
    rw [← integral_sub (ht_dens_int z w x y) (ht_dens_int z w (flip i x) y), integral_div]
    exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (by norm_num)
  refine (lintegral_mono he).trans ?_
  rw [lintegral_lintegral_swap (f := fun y β => ENNReal.ofReal (d y β)) hdc.measurable.ennreal_ofReal.aemeasurable]
  have hb : ∀ᵐ β ∂(ampBox r), β i ∈ Set.Icc (1/2:ℝ) (3/2) := by
    have hu : ∀ᵐ b ∂(ampLaw : Measure ℝ), b ∈ Set.Icc (1/2:ℝ) (3/2) :=
      ae_restrict_mem measurableSet_Icc
    exact (measurePreserving_eval (fun _ : Fin r => (ampLaw : Measure ℝ)) i).quasiMeasurePreserving.ae hu
  apply le_trans (b := ∫⁻ _β, ENNReal.ofReal (1 - Real.exp (-(5 / 2) * z^2 * 9) / 2) ∂(ampBox r))
  · apply lintegral_mono_ae
    filter_upwards [hb] with β hβ
    exact gauss_pair_l1 z hz _ _ 9 (ht_flip_sq w hw i x β hβ)
  · simp

end WalshPair

open WalshPair in
theorem ht_uniform : L43 := by
  intro z hz r w hw hr
  have : IsProbabilityMeasure (ampBox r) := by unfold ampBox; infer_instance
  rw [br_eq_walsh]
  let i : Fin r := ⟨0, hr⟩
  refine paired_l1 (fun _ => true) i rfl _ (fun x => ?_) _ (fun x => ?_)
  · exact ((ht_dens_cont z w x).stronglyMeasurable.integral_prod_right (ν := ampBox r)).measurable
  · refine (ht_pair_int z hz w hw i x).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _)))
    rw [show -(5/2:ℝ)*z^2*9 = -45*z^2/2 by ring]
    linarith [Real.exp_pos (-45*z^2/2)]

end SqueezeSense
end

-- Targets.Lemma44
section
/-! Lemma 44. Split at r = 60z. In the large-r regime we allow the geometric
term 5/6 of the target bound, leaving 1/6 for the Gaussian tail. -/

private lemma l44_small (z t : ℝ) (hz : 1 ≤ z) (ht : t ≤ 60 * z) :
    Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2)) ≤
      Real.exp (-(Real.exp (-25 * z ^ 2)) * t / 30) := by
  have h12 : 12 ≤ Real.exp (5 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (x := 5 / 2) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hz' : z ≤ Real.exp (5 * (z ^ 2 - 1) / 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith
  have he : t ≤ 5 * Real.exp (5 * z ^ 2 / 2) := by
    rw [show 5 * z ^ 2 / 2 = 5 / 2 + 5 * (z ^ 2 - 1) / 2 by ring, Real.exp_add]
    linarith [mul_le_mul h12 hz' (by linarith) (Real.exp_pos _).le]
  have h := mul_le_mul_of_nonneg_left he (Real.exp_pos (-25 * z ^ 2)).le
  rw [mul_left_comm _ (5 : ℝ), ← Real.exp_add,
    show -25 * z ^ 2 + 5 * z ^ 2 / 2 = -45 * z ^ 2 / 2 by ring] at h
  exact Real.exp_le_exp.mpr (by linarith)

/-- For t ≥ 60, the quadratic prefactor is dominated by the exponential even
at the left endpoint. The square of the tangent line controls the rest. -/
private lemma l44_prefactor (z t : ℝ) (hz : 1 ≤ z) (ht : 60 * z ≤ t) :
    3 * z * t ≤ 5 / 6 * Real.exp (0.09 * t) := by
  have ht' : 60 ≤ t := by linarith
  have h6 : 6 ≤ Real.exp (1.8) := by
    have h := Real.sum_le_exp_of_nonneg (x := 1.8) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h216 : 216 ≤ Real.exp (5.4) := by
    rw [show (5.4 : ℝ) = ((3 : ℕ) : ℝ) * 1.8 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h6 3)
  have hu : t / 60 ≤ Real.exp (0.045 * (t - 60)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hu2 := pow_le_pow_left₀ (by linarith : 0 ≤ t / 60) hu 2
  have hh := mul_le_mul h216 hu2 (sq_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul, ← Real.exp_add,
    show 5.4 + ((2 : ℕ) : ℝ) * (0.045 * (t - 60)) = 0.09 * t by push_cast; ring] at hh
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t by linarith)]

private lemma l44_geometric (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (hr : 60 * z ≤ r) :
    3 * z * r * (0.91 : ℝ) ^ r ≤ 5 / 6 * Real.exp (-0.002 * r) := by
  have h : 0.91 ≤ Real.exp (-0.092) := by
    rw [show (-0.092 : ℝ) = -0.046 + -0.046 by norm_num, Real.exp_add, ← sq]
    have h' := Real.add_one_le_exp (-0.046)
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h' 2)
  have he := mul_le_mul (l44_prefactor z r hz hr)
    (pow_le_pow_left₀ (by norm_num) h r) (by positivity) (by positivity)
  rw [← Real.exp_nat_mul, mul_assoc (5 / 6 : ℝ), ← Real.exp_add,
    show 0.09 * (r : ℝ) + r * -0.092 = -0.002 * r by ring] at he
  exact he

private lemma l44_tail (t : ℝ) (ht : 60 ≤ t) :
    Real.exp (-t ^ 2 / 2) ≤ 1 / 6 * Real.exp (-0.002 * t) := by
  rw [← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  refine (Real.exp_le_exp.mpr (show -t ^ 2 / 2 - -0.002 * t ≤ -5 by nlinarith)).trans ?_
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp 5]

theorem l44_direct (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (hr : 2 ≤ r) :
    min (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2)))
      (3 * z * r * (0.91 : ℝ) ^ r + Real.exp (-(r : ℝ) ^ 2 / 2)) ≤
      Real.exp (-(Real.exp (-25 * z ^ 2)) * r / 30) := by
  rcases le_total (r : ℝ) (60 * z) with h | h
  · exact min_le_of_left_le (l44_small z r hz h)
  apply min_le_of_right_le
  have he : Real.exp (-25 * z ^ 2) ≤ 0.06 := by
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (25 * z ^ 2)]
  have hb := add_le_add (l44_geometric z hz r h) (l44_tail r (by linarith))
  refine hb.trans (le_trans (b := Real.exp (-0.002 * r)) (by linarith) ?_)
  apply Real.exp_le_exp.mpr
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ r by linarith)]
end


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (hpq : MatchingMarginals (T - c) p q)
    (hne : p ≠ q) (n : ℕ) (F : FTree T Bool) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (hp : (2 / 3 : ENNReal) ≤ F.succProb (vz z) (htLaw p) (fun a => !a))
    (hq : (2 / 3 : ENNReal) ≤ F.succProb (vz z) (htLaw q) (fun a => a)) :
    2 / (3 * l1Dist p q) * (∑ r ∈ Finset.range c, (T.choose r : ℝ))⁻¹ *
        Real.exp (Real.exp (-25 * z ^ 2) * ((T : ℝ) - c + 1) / 30) ≤ n := by
  exact (direct48 (l27_direct) (ht_leaf) (ht_rates coin_total (of_unit_mixture_testing) (ht_local (large_ht (ht_uniform) (fun z hz r w => br_l2_of_fourier z hz r w (br_integrable z hz r w) (br_continuous z hz r w) (br_fourier_bound sine_amp z hz r w))) (ht_uniform) (l44_direct)))) T hT z hz c hc p q hpq hne n F hF hp hq
