-- Prove2me | solution 1 for Kyprianou.Ch06.geometricPersistenceBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:47:10.624921+00:00
-- url     : https://prove2.me/submissions/17c36b9d-9012-482b-b682-507168927064

import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.Floor
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Compare geometric-horizon persistence with persistence before a
fixed deterministic time. The ceiling cutoff controls the clock mass. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (B : Set Real) (hB : MeasurableSet B) (h d : NNReal) (hh : 0<h) (hd : 0<d) :
    let q := Real.exp (-(h:Real))
    let p := 1-q
    let g := geometricMeasure (⟨p,by dsimp [p,q]; exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.coe_nonneg)),by dsimp [p,q]; linarith [Real.exp_pos (-(h:Real))]⟩ : unitInterval)
    let Q := P.prod g
    let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
    let C : Set (Omega × Nat) := {z | ∀ j : Nat, 0<j → j≤z.2 → X ((j:NNReal)*h) z.1∉B}
    P A * ENNReal.ofReal (1-Real.exp (-(d:Real))) ≤ Q C ∧
      Q C ≤ P A + ENNReal.ofReal (1-Real.exp (-(d:Real)-(h:Real))) := by
  dsimp only
  let q := Real.exp (-(h:Real))
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast hh))
  let p := 1-q
  let u : unitInterval := ⟨p,sub_nonneg.mpr hq1.le,by dsimp [p]; linarith⟩
  let g := geometricMeasure u
  let Q := P.prod g
  let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
  let C : Set (Omega × Nat) := {z | ∀ j : Nat, 0<j → j≤z.2 → X ((j:NNReal)*h) z.1∉B}
  let n := Nat.ceil ((d:Real)/(h:Real))
  have hnlo : (d:Real)≤(n:Real)*(h:Real) := (div_le_iff₀ (by exact_mod_cast hh)).mp (Nat.le_ceil _)
  have hnhi : (n:Real)*(h:Real)<(d:Real)+(h:Real) := by
    calc
      _ < ((d:Real)/(h:Real)+1)*(h:Real) := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg d.coe_nonneg h.coe_nonneg)) (by exact_mod_cast hh)
      _ = _ := by rw [add_mul,div_mul_cancel₀ _ (by exact_mod_cast ne_of_gt hh),one_mul]
  have hA : MeasurableSet A := by
    rw [show A = ⋂ j : Nat, {w | 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B} by ext w; simp [A]]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : 0<j ∧ (j:NNReal)*h<d
    · have he : {w | 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B} = (X ((j:NNReal)*h) ⁻¹' B)ᶜ := by ext w; simp [hj.1,hj.2]
      rw [he]
      exact (hX ((j:NNReal)*h) hB).compl
    · rcases not_and_or.mp hj with h|h <;> simp [h]
  have hu : u≠0 := fun he => (ne_of_gt (sub_pos.mpr hq1)) (congrArg Subtype.val he)
  have hz : Measurable (fun k : Nat => (k:WithTop Nat)) := measurable_of_countable _
  have hg := geometricCountSurvivalWithInfinity g (fun k : Nat => (k:WithTop Nat)) hz q ⟨hq0,hq1.le⟩
    (fun k => by
      rw [show {w : Nat | (w:WithTop Nat)=(k:WithTop Nat)}={k} by ext w; simp]
      rw [geometricMeasure_singleton hu]
      congr 1
      change (1-(1-q))^k*(1-q)=(1-q)*q^k
      rw [sub_sub_cancel]
      ring) n
  have htail : g (Ici n)=ENNReal.ofReal (q^n) := by
    simpa [Ici,WithTop.coe_le_coe] using hg
  have hlow : g (Iio n)=ENNReal.ofReal (1-q^n) := by
    rw [← Set.compl_Ici,measure_compl measurableSet_Ici (measure_ne_top _ _),htail,measure_univ,
      ← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (pow_nonneg hq0.le _)]
  have hleft : A ×ˢ Iio n ⊆ C := by
    rintro ⟨w,k⟩ ⟨hw,hk⟩ j hj hjk
    have hjn : j<n := lt_of_le_of_lt hjk hk
    have hj' : (j:Real) < (d:Real)/(h:Real) := by
      have hceil : j < Nat.ceil ((d:Real)/(h:Real)) := hjn
      exact Nat.lt_ceil.mp hceil
    exact hw j hj (by exact_mod_cast (lt_div_iff₀ (by exact_mod_cast hh)).mp hj')
  have hright : C ⊆ (A ×ˢ univ) ∪ (univ ×ˢ Iio n) := by
    rintro ⟨w,k⟩ hw
    by_cases hk : k<n
    · exact Or.inr ⟨mem_univ _,hk⟩
    · apply Or.inl
      refine ⟨?_,mem_univ _⟩
      intro j hj hjd
      have hjn : j<n := Nat.lt_ceil.mpr ((lt_div_iff₀ (by exact_mod_cast hh)).mpr (by exact_mod_cast hjd))
      exact hw j hj (hjn.le.trans (le_of_not_gt hk))
  have hlow' : P A*g (Iio n) ≤ Q C := by
    rw [← Measure.prod_prod]
    exact measure_mono hleft
  have hup' : Q C≤P A+g (Iio n) := by
    refine (measure_mono hright).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul]
  have he : q^n=Real.exp (-(n:Real)*(h:Real)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hlow,he] at hlow' hup'
  change _ ≤ Q C ∧ Q C≤_
  refine ⟨?_,?_⟩
  · refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) (P A)).trans hlow'
    linarith [Real.exp_le_exp.mpr (show -(n:Real)*(h:Real)≤-(d:Real) by linarith)]
  · refine hup'.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) (P A))
    linarith [Real.exp_le_exp.mpr (show -(d:Real)-(h:Real)≤-(n:Real)*(h:Real) by linarith)]
