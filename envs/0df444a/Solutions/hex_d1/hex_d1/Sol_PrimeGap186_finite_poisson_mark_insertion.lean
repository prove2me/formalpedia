-- Prove2me | solution 1 for PrimeGap186.finite_poisson_mark_insertion
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:25:18.880537+00:00
-- url     : https://prove2.me/submissions/c1c0cddf-a098-45b3-90e3-2d0a153fb90d

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace PrimeGap186.Insertion
abbrev A := FiniteMeasure ℝ
lemma liftMeas {Ω : Type} [MeasurableSpace Ω] (f : Ω → A)
    (hf : Measurable (fun x => (f x : Measure ℝ))) : Measurable f :=
  hf.subtype_mk (p := fun m => IsFiniteMeasure m) (h := fun x => (f x).property)
def mark (u : ℝ) : A := by
  let atom : FiniteMeasure ℝ := ⟨Measure.dirac u, inferInstance⟩
  exact u.toNNReal • atom
lemma markMeas : Measurable mark := by
  apply liftMeas
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun u : ℝ => ENNReal.ofReal u * Measure.dirac u s)
  exact measurable_id.ennreal_ofReal.mul ((Measure.measurable_coe hs).comp Measure.measurable_dirac)
lemma madd {Ω : Type} [MeasurableSpace Ω] {f g : Ω → A}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x + g x) := by
  apply liftMeas
  exact (measurable_subtype_coe.comp hf).add (measurable_subtype_coe.comp hg)
lemma empMeas (n : ℕ) : Measurable (weightedEmpirical n) := by
  change Measurable (fun x : Fin n → ℝ => ∑ i, mark (x i))
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact madd (markMeas.comp (measurable_pi_apply i)) ih
def pick (n : ℕ) (x : ℕ → ℝ) (i : Fin n) := x i.val
lemma pick_meas (n : ℕ) : Measurable (pick n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val
lemma pick_law (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => P)).map (pick n) = Measure.pi (fun _ : Fin n => P) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (pick_meas _) (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
  let I := Finset.range n
  let t := fun j : ℕ => if h : j < n then s ⟨j,h⟩ else Set.univ
  have he : pick n ⁻¹' (Set.univ.pi s) = (I:Set ℕ).pi t := by
    ext x
    constructor
    · intro hx j hj
      have hj' : j < n := Finset.mem_range.mp hj
      simpa [t,hj',pick] using hx ⟨j,hj'⟩ (Set.mem_univ _)
    · intro hx i _
      simpa [t,pick] using hx i.val (Finset.mem_range.mpr i.isLt)
  rw [he, Measure.infinitePi_pi _ (by intro i _; unfold t; split <;> simp [hs])]
  symm
  exact Finset.prod_bij (fun i _ => i.val) (by intro i _; exact Finset.mem_range.mpr i.isLt)
    (by intro i _ j _ h; exact Fin.ext h)
    (by intro i hi; exact ⟨⟨i,Finset.mem_range.mp hi⟩,Finset.mem_univ _,rfl⟩)
    (by intro i _; simp [t])

def iid (μ : A) (n : ℕ) := Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))
def draw (p : ℕ × (ℕ → ℝ)) := weightedEmpirical p.1 (pick p.1 p.2)
lemma drawMeas : Measurable draw :=
  measurable_from_prod_countable_right (fun n => (empMeas n).comp (pick_meas n))

lemma expand (μ : A) (f : A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂finitePoissonLaw μ) =
    ∑' n, (∫⁻ x, f (weightedEmpirical n x) ∂iid μ n) * poissonMeasure μ.mass {n} := by
  change (∫⁻ a, f a ∂Measure.map draw ((poissonMeasure μ.mass).prod
      (Measure.infinitePi (fun _ : ℕ => (μ.normalize : Measure ℝ))))) = _
  rw [lintegral_map hf drawMeas, lintegral_prod (fun a => f (draw a)) (hf.comp drawMeas).aemeasurable, lintegral_countable']
  apply tsum_congr
  intro n
  congr 1
  unfold iid
  rw [← pick_law, lintegral_map (f := fun x => f (weightedEmpirical n x)) (hf.comp (empMeas n)) (pick_meas n)]
  rfl

lemma one (μ : A) (n : ℕ) (i : Fin (n+1)) (S : Set ℝ) (hs : MeasurableSet S)
    (f : A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ (x : Fin (n+1) → ℝ), (mark (x i) : Measure ℝ) S * f (weightedEmpirical (n+1) x) ∂iid μ (n+1)) =
    ∫⁻ y, ∫⁻ u, (mark u : Measure ℝ) S * f (mark u + weightedEmpirical n y)
      ∂(μ.normalize : Measure ℝ) ∂iid μ n := by
  let G := fun p : ℝ × (Fin n → ℝ) =>
    (mark p.1 : Measure ℝ) S * f (mark p.1 + weightedEmpirical n p.2)
  have mg : Measurable G :=
    ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (markMeas.comp measurable_fst))).mul
      (hf.comp (madd (markMeas.comp measurable_fst) ((empMeas n).comp measurable_snd)))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have he (x : Fin (n+1) → ℝ) : weightedEmpirical (n+1) x =
      mark (x i) + weightedEmpirical n (fun j => x (i.succAbove j)) :=
    i.sum_univ_succAbove (fun j => mark (x j))
  simp_rw [he]
  change (∫⁻ x, G (e x) ∂iid μ (n+1)) = _
  unfold iid
  rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (μ.normalize : Measure ℝ)) i).lintegral_comp mg,
    lintegral_prod_symm' _ mg]
def gain (μ : Measure ℝ) (S : Set ℝ) (f : A → ℝ≥0∞) (a : A) :=
  ∫⁻ u, (mark u : Measure ℝ) S * f (mark u + a) ∂μ
lemma gainMeas (μ : Measure ℝ) [SFinite μ] (S : Set ℝ) (hs : MeasurableSet S)
    (f : A → ℝ≥0∞) (hf : Measurable f) : Measurable (gain μ S f) := by
  have g : Measurable (fun p : A × ℝ =>
      (mark p.2 : Measure ℝ) S * f (mark p.2 + p.1)) :=
    ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (markMeas.comp measurable_snd))).mul
      (hf.comp (madd (markMeas.comp measurable_snd) measurable_fst))
  exact g.lintegral_prod_right'

lemma shift (r : ℝ≥0) (n : ℕ) :
    (↑(n+1 : ℕ) : ℝ≥0∞) * poissonMeasure r {n+1} = (r : ℝ≥0∞) * poissonMeasure r {n} := by
  have e : ((n+1 : ℕ) : ℝ) * (Real.exp (-(r:ℝ)) * (r:ℝ)^(n+1) / ((n+1).factorial:ℝ)) =
      (r:ℝ) * (Real.exp (-(r:ℝ)) * (r:ℝ)^n / (n.factorial:ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  have hh := congrArg ENNReal.ofReal e
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] at hh
  rw [poissonMeasure_singleton, poissonMeasure_singleton]
  exact hh

lemma allMarks (μ : A) (n : ℕ) (S : Set ℝ) (hs : MeasurableSet S)
    (f : A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, (weightedEmpirical (n+1) x : Measure ℝ) S *
          f (weightedEmpirical (n+1) x) ∂iid μ (n+1)) =
    (↑(n+1 : ℕ) : ℝ≥0∞) *
    ∫⁻ y, gain (μ.normalize : Measure ℝ) S f (weightedEmpirical n y) ∂iid μ n := by
  have e (x : Fin (n+1) → ℝ) : (weightedEmpirical (n+1) x : Measure ℝ) S =
      ∑ i, (mark (x i) : Measure ℝ) S := by
    change ((↑(∑ i, mark (x i))) : Measure ℝ) S = _
    rw [FiniteMeasure.toMeasure_sum, Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [e, Finset.sum_mul]
  rw [lintegral_finsetSum (f := fun (i : Fin (n+1)) (x : Fin (n+1) → ℝ) => (mark (x i) : Measure ℝ) S * f (weightedEmpirical (n+1) x)) Finset.univ (fun i _ =>
    ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (markMeas.comp
       (measurable_pi_apply i)))).mul (hf.comp (empMeas (n+1))))]
  simp_rw [one μ n _ S hs f hf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl
end PrimeGap186.Insertion
open PrimeGap186 PrimeGap186.Insertion
set_option maxHeartbeats 1500000 in
theorem solution (μ : FiniteMeasure ℝ) (S : Set ℝ)
    (hs : MeasurableSet S) (f : FiniteMeasure ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a : FiniteMeasure ℝ, (a : Measure ℝ) S * f a ∂finitePoissonLaw μ) =
    ∫⁻ a, ∫⁻ u, let b := weightedEmpirical 1 (fun _ => u);
                  (b : Measure ℝ) S * f (b + a) ∂(μ : Measure ℝ) ∂finitePoissonLaw μ := by
  have singleton (u : ℝ) : weightedEmpirical 1 (fun _ => u) = mark u := by
    change (∑ _i : Fin 1, mark u) = _
    simp
  simp only [singleton]
  change _ = ∫⁻ a, gain (μ : Measure ℝ) S f a ∂finitePoissonLaw μ
  rw [expand μ (fun a : A => (a : Measure ℝ) S * f a) (((Measure.measurable_coe hs).comp measurable_subtype_coe).mul hf),
    expand μ _ (gainMeas _ _ hs _ hf)]
  rw [← Nat.succ_injective.tsum_eq (by
    intro n hn
    cases n with
    | zero =>
      exfalso
      apply hn
      simp [weightedEmpirical]
    | succ n => exact ⟨n,rfl⟩)]
  apply tsum_congr
  intro n
  have eg (a : A) : gain (μ : Measure ℝ) S f a = (μ.mass : ℝ≥0∞) *
      gain (μ.normalize : Measure ℝ) S f a := by
    have hm : (μ : Measure ℝ) = (μ.mass : ℝ≥0∞) • (μ.normalize : Measure ℝ) := by
      exact congrArg (fun z : A => (z : Measure ℝ)) μ.self_eq_mass_smul_normalize
    unfold gain
    rw [hm,lintegral_smul_measure,smul_eq_mul]
  rw [allMarks μ n S hs f hf]
  simp_rw [eg]
  rw [lintegral_const_mul _ (f := fun y => gain (μ.normalize : Measure ℝ) S f (weightedEmpirical n y)) ((gainMeas _ _ hs _ hf).comp (empMeas _))]
  rw [mul_comm (↑(n+1 : ℕ) : ℝ≥0∞),mul_assoc,shift]
  ac_rfl
