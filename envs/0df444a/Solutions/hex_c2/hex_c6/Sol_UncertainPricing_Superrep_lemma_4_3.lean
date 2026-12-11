-- Prove2me | solution 1 for UncertainPricing.Superrep.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:08:22.303356+00:00
-- url     : https://prove2.me/submissions/83f6e838-2a4b-40e4-aa3d-f7b2633e538b

import Mathlib
import Definitions.hex_df.hex_e4.Def_UncertainPricing_Superrep_Setting

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

namespace UncertainPricing.Superrep

noncomputable section

private instance pathSecondCountable (T : ℝ) : SecondCountableTopology (Ω T) :=
  inferInstanceAs (SecondCountableTopology {ω : C(Set.Icc (0 : ℝ) T, ℝ) //
    ∀ h : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T, ω ⟨0, h⟩ = 0})

private def minorants {X : Type*} [TopologicalSpace X] (F : X → ℝ≥0∞) : Set (X → ℝ≥0∞) :=
  {u | ∃ φ : X →ᵇ ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x, ENNReal.ofReal (φ x) ≤ F x) ∧
    u = fun x => ENNReal.ofReal (φ x)}

private theorem minorants_isLUB {X : Type*} [TopologicalSpace X] [NormalSpace X] [T1Space X]
    {F : X → ℝ≥0∞} (hF : LowerSemicontinuous F) : IsLUB (minorants F) F := by
  constructor
  · rintro u ⟨φ, _, hle, rfl⟩
    exact hle
  · intro G hG x
    apply le_of_forall_lt
    intro r hr
    obtain ⟨q, hrq, hq⟩ := exists_between hr
    have hqt : q ≠ ⊤ := (hq.trans_le le_top).ne
    let U : Set X := {y | q < F y}
    have hU : IsOpen U := hF.isOpen_preimage q
    have hx : x ∈ U := hq
    obtain ⟨v, hv0, hv1, hv⟩ := exists_continuous_zero_one_of_isClosed
      hU.isClosed_compl isClosed_singleton (by simpa [Set.disjoint_singleton_right] using hx)
    let φ : X →ᵇ ℝ := ofNormedAddCommGroup (fun y => q.toReal * v y)
      (continuous_const.mul v.continuous) q.toReal (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hv y).1)]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hv y).2)
    have hn (y : X) : 0 ≤ φ y := mul_nonneg ENNReal.toReal_nonneg (hv y).1
    have hb (y : X) : ENNReal.ofReal (φ y) ≤ F y := by
      change ENNReal.ofReal (q.toReal * v y) ≤ F y
      by_cases hy : y ∈ U
      · calc
          _ ≤ ENNReal.ofReal q.toReal := ENNReal.ofReal_le_ofReal
            (mul_le_of_le_one_right ENNReal.toReal_nonneg (hv y).2)
          _ = q := ENNReal.ofReal_toReal hqt
          _ ≤ F y := hy.le
      · rw [show v y = 0 from hv0 hy, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
    have hφ := hG (show (fun y => ENNReal.ofReal (φ y)) ∈ minorants F from ⟨φ, hn, hb, rfl⟩) x
    change ENNReal.ofReal (q.toReal * v x) ≤ G x at hφ
    rw [show v x = 1 from hv1 (Set.mem_singleton x), mul_one, ENNReal.ofReal_toReal hqt] at hφ
    exact hrq.trans_le hφ

private theorem capLsc_eq {T : ℝ} (Ps : Set (Measure (Ω T)))
    (F : Ω T → ℝ≥0∞) (hF : LowerSemicontinuous F) :
    capLsc Ps F = ⨆ P ∈ Ps, (∫⁻ x, F x ^ (2 : ℕ) ∂P) ^ (1 / 2 : ℝ) := by
  have norm_eq (P : Measure (Ω T)) (φ : Ω T →ᵇ ℝ) (hφ : ∀ x, 0 ≤ φ x) :
      eLpNorm (φ : Ω T → ℝ) 2 P =
        (∫⁻ x, ENNReal.ofReal (φ x) ^ (2 : ℕ) ∂P) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    congr 2
    funext x
    rw [Real.enorm_eq_ofReal (hφ x)]
  apply le_antisymm
  · refine iSup₂_le fun φ hφ => iSup₂_le fun P hP => ?_
    rw [norm_eq P φ fun x => (hφ x).1]
    refine le_iSup₂_of_le P hP (ENNReal.rpow_le_rpow ?_ (by norm_num))
    exact lintegral_mono fun x => pow_le_pow_left₀ (zero_le) (hφ x).2 _
  · classical
    obtain ⟨S, hS, hc, hSup⟩ := exists_countable_lowerSemicontinuous_isLUB
      (𝓕 := minorants F) (by
        rintro _ ⟨φ, _, _, rfl⟩
        exact (ENNReal.continuous_ofReal.comp φ.continuous).lowerSemicontinuous)
      (minorants_isLUB hF)
    have : Countable S := hc.to_subtype
    let Φ (s : S) : Ω T →ᵇ ℝ := (hS s.property).choose
    have hΦ (s : S) := (hS s.property).choose_spec
    have hFsup (x : Ω T) : F x = ⨆ s : S, s.val x := by
      have heq : F = ⨆ s : S, s.val := hSup.unique (by
        simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
          (isLUB_iSup (f := fun s : S => s.val)))
      exact (congrFun heq x).trans iSup_apply
    have hcont (A : Finset S) : ∃ φ : Ω T →ᵇ ℝ, (∀ x, 0 ≤ φ x) ∧
        ∀ x, ENNReal.ofReal (φ x) = ⨆ s ∈ A, s.val x := by
      induction A using Finset.induction_on with
      | empty => exact ⟨0, by simp, by simp⟩
      | @insert s A hs ih =>
        obtain ⟨φ, hn, hφ⟩ := ih
        refine ⟨Φ s ⊔ φ, fun x => (hΦ s).1 x |>.trans (le_max_left ..), fun x => ?_⟩
        change ENNReal.ofReal (max (Φ s x) (φ x)) = _
        rw [Monotone.map_max ENNReal.ofReal_mono, hφ, Finset.iSup_insert, (hΦ s).2.2]
    refine iSup₂_le fun P hP => ?_
    let u (A : Finset S) (x : Ω T) := ⨆ s ∈ A, s.val x
    have hu : Monotone u := fun A D hAD x => iSup₂_le fun s hs => le_iSup₂_of_le s (hAD hs) le_rfl
    have hm : ∀ A, Measurable (fun x => u A x ^ (2 : ℕ)) := by
      intro A
      obtain ⟨φ, _, hφ⟩ := hcont A
      simp_rw [u, ← hφ]
      exact (ENNReal.continuous_ofReal.comp φ.continuous).measurable.pow_const _
    have hFu (x : Ω T) : F x ^ (2 : ℕ) = ⨆ A : Finset S, u A x ^ (2 : ℕ) := by
      have eq : F x = ⨆ A : Finset S, u A x := by
        rw [hFsup]
        apply le_antisymm
        · exact iSup_le fun s => le_iSup_of_le {s} (by simp [u])
        · exact iSup_le fun A => iSup₂_le fun s _ => le_iSup (fun s : S => s.val x) s
      rw [eq, ENNReal.iSup_pow]
    simp_rw [hFu]
    rw [lintegral_iSup_directed_of_measurable hm (fun A D =>
      ⟨A ∪ D, (fun x => pow_le_pow_left₀ zero_le (hu Finset.subset_union_left x) _),
        (fun x => pow_le_pow_left₀ zero_le (hu Finset.subset_union_right x) _)⟩),
      ← ENNReal.orderIsoRpow_apply (1 / 2 : ℝ) (by norm_num), OrderIso.map_iSup]
    simp only [ENNReal.orderIsoRpow_apply]
    refine iSup_le fun A => ?_
    obtain ⟨φ, hn, hφ⟩ := hcont A
    have hb (x : Ω T) : ENNReal.ofReal (φ x) ≤ F x := by
      rw [hφ, hFsup]
      exact iSup₂_le fun s _ => le_iSup (fun s : S => s.val x) s
    simp_rw [u, ← hφ]
    rw [← norm_eq P φ hn]
    exact le_iSup₂_of_le φ (fun x => ⟨hn x, hb x⟩) (le_iSup₂_of_le P hP le_rfl)

private theorem cap_mono_enorm {T : ℝ} {Ps : Set (Measure (Ω T))} {f g : Ω T → ℝ}
    (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) : cap Ps f ≤ cap Ps g := by
  exact le_iInf fun F => le_iInf fun hF => le_iInf fun hg =>
    iInf_le_of_le F (iInf_le_of_le hF (iInf_le _ fun x => (h x).trans (hg x)))

private theorem cap_le_majorant {T : ℝ} {Ps : Set (Measure (Ω T))} {f : Ω T → ℝ}
    {F : Ω T → ℝ≥0∞} (hF : LowerSemicontinuous F) (hf : ∀ x, ‖f x‖ₑ ≤ F x) :
    cap Ps f ≤ capLsc Ps F := iInf_le_of_le _ (iInf_le_of_le hF (iInf_le _ hf))

private theorem cap_zero {T : ℝ} (Ps : Set (Measure (Ω T))) : cap Ps (fun _ => 0) = 0 := by
  apply le_antisymm _ zero_le
  refine (cap_le_majorant (F := fun _ => 0) lowerSemicontinuous_const (by simp)).trans ?_
  rw [capLsc_eq _ _ lowerSemicontinuous_const]
  simp

private theorem l2_add {X : Type*} [MeasurableSpace X] (P : Measure X) {F G : X → ℝ≥0∞}
    (hF : AEMeasurable F P) (hG : AEMeasurable G P) :
    (∫⁻ x, (F x + G x) ^ (2 : ℕ) ∂P) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, F x ^ (2 : ℕ) ∂P) ^ (1 / 2 : ℝ) +
      (∫⁻ x, G x ^ (2 : ℕ) ∂P) ^ (1 / 2 : ℝ) := by
  simpa only [Pi.add_apply, ENNReal.rpow_ofNat] using
    ENNReal.lintegral_Lp_add_le hF hG (p := 2) (by norm_num)

private theorem cap_le_add {T : ℝ} {Ps : Set (Measure (Ω T))} {f g k : Ω T → ℝ}
    (hk : ∀ x, ‖k x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ) : cap Ps k ≤ cap Ps f + cap Ps g := by
  unfold cap at *
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun F => le_iInf fun hF => le_iInf fun hf =>
    le_iInf fun G => le_iInf fun hG => le_iInf fun hg => ?_
  change cap Ps k ≤ capLsc Ps F + capLsc Ps G
  have hadd : LowerSemicontinuous (fun x => F x + G x) := hF.add hG
  refine (cap_le_majorant hadd (fun x => (hk x).trans (add_le_add (hf x) (hg x)))).trans ?_
  rw [capLsc_eq _ _ hadd, capLsc_eq _ _ hF, capLsc_eq _ _ hG]
  exact iSup₂_le fun P hP => (l2_add P hF.measurable.aemeasurable hG.measurable.aemeasurable).trans
    (add_le_add (le_iSup₂_of_le P hP le_rfl) (le_iSup₂_of_le P hP le_rfl))

private theorem cap_add {T : ℝ} (Ps : Set (Measure (Ω T))) (f g : Ω T → ℝ) :
    cap Ps (fun x => f x + g x) ≤ cap Ps f + cap Ps g :=
  cap_le_add fun x => enorm_add_le (f x) (g x)

private theorem polar_union {T : ℝ} {Ps : Set (Measure (Ω T))} {A D : Set (Ω T)}
    (hA : IsPolar Ps A) (hD : IsPolar Ps D) : IsPolar Ps (A ∪ D) := by
  classical
  unfold IsPolar at *
  apply le_antisymm _ zero_le
  refine (cap_le_add (f := A.indicator 1) (g := D.indicator 1) ?_).trans (by rw [hA, hD, add_zero])
  intro x
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ D <;> simp [Set.indicator, hx, hy]

private theorem measure_polar_null {T : ℝ} {Ps : Set (Measure (Ω T))} {P : Measure (Ω T)}
    (hP : P ∈ Ps) {A : Set (Ω T)} (hA : IsPolar Ps A) : P A = 0 := by
  classical
  suffices hh : (P A) ^ (1 / 2 : ℝ) ≤ cap Ps (A.indicator 1) by
    rw [hA, le_zero_iff, ENNReal.rpow_eq_zero_iff_of_pos (by norm_num)] at hh
    exact hh

  refine le_iInf fun F => le_iInf fun hF => le_iInf fun hdom => ?_
  have hsub : A ⊆ {x | 1 ≤ F x ^ (2 : ℕ)} := by
    intro x hx
    have h := hdom x
    simp [Set.indicator_of_mem hx] at h
    simpa using pow_le_pow_left₀ (a := (1 : ℝ≥0∞)) zero_le h 2
  rw [capLsc_eq _ _ hF]
  exact le_iSup₂_of_le P hP (ENNReal.rpow_le_rpow
    (meas_le_lintegral₀ (hF.measurable.pow_const _).aemeasurable hsub)
    (by norm_num))

private theorem elem_integral_mean {T : ℝ} {P : Measure (Ω T)}
    (hP : IsMartingaleMeasure P) (h : ElemIntegrand T) :
    Integrable h.integral P ∧ ∫ x, h.integral x ∂P = 0 := by
  have := hP.1
  let d (i : Fin (h.N + 1)) : Ω T → ℝ := B (h.t i.succ) - B (h.t i.castSucc)
  have hd (i : Fin (h.N + 1)) : Integrable (d i) P := (hP.2.integrable _).sub (hP.2.integrable _)
  have hm (i : Fin (h.N + 1)) : Integrable ((h.k i : Ω T → ℝ) * d i) P :=
    (hd i).bdd_mul (h.k i).continuous.aestronglyMeasurable
      (Eventually.of_forall (h.k i).norm_coe_le_norm)
  have hz (i : Fin (h.N + 1)) : (∫ x, ((h.k i : Ω T → ℝ) * d i) x ∂P) = 0 := by
    let t := h.t i.castSucc
    have hdz : P[d i | canonFilt T t] =ᵐ[P] 0 := by
      filter_upwards [condExp_sub (hP.2.integrable (h.t i.succ)) (hP.2.integrable t) (canonFilt T t),
        hP.2.condExp_ae_eq (h.mono (Fin.castSucc_le_succ (i := i))), hP.2.condExp_ae_eq (i := t) le_rfl]
        with x hsub hnext hcur
      change P[d i | canonFilt T t] x = 0
      rw [hsub, Pi.sub_apply, hnext, hcur, sub_self]
    rw [← integral_condExp ((canonFilt T).le t)]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (h.meas i).stronglyMeasurable (hm i) (hd i), hdz]
      with x hmul hz
    change P[((h.k i : Ω T → ℝ) * d i) | canonFilt T t] x = (0 : Ω T → ℝ) x
    rw [hmul, Pi.mul_apply, hz]; simp
  have heq : h.integral = ∑ i, (h.k i : Ω T → ℝ) * d i := by
    funext x
    simp [ElemIntegrand.integral, d, Finset.sum_apply]
  rw [heq]
  refine ⟨integrable_finsetSum' _ (fun i _ => hm i), ?_⟩
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => hm i)]
  exact Finset.sum_eq_zero fun i _ => hz i

private theorem eLpNorm_le_cap {T : ℝ} {Ps : Set (Measure (Ω T))} {P : Measure (Ω T)}
    (hP : P ∈ Ps) {f g : Ω T → ℝ} (h : ∀ᵐ x ∂P, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eLpNorm f 2 P ≤ cap Ps g := by
  refine le_iInf fun F => le_iInf fun hF => le_iInf fun hg => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), capLsc_eq _ _ hF]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  refine le_iSup₂_of_le P hP (ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num))
  filter_upwards [h] with x hx
  exact pow_le_pow_left₀ zero_le (hx.trans (hg x)) _

private theorem integral_le_hedge_cost {T : ℝ} {Ps : Set (Measure (Ω T))} {P : Measure (Ω T)}
    (hP : P ∈ Ps) (hm : IsMartingaleMeasure P) {μU : StieltjesFunction ℝ} {f g : Ω T → ℝ}
    (hf : Integrable f P) {a : ℝ} (hg : InK Ps μU g) (h : QS Ps (fun x => f x ≤ a + g x)) :
    (∫ x, f x ∂P) ≤ a := by
  have := hm.1
  obtain ⟨A, hA, h⟩ := h
  have hAE : ∀ᵐ x ∂P, f x ≤ a + g x := by
    have ha : ∀ᵐ x ∂P, x ∉ A := ae_iff.mpr (by simpa using measure_polar_null hP hA)
    filter_upwards [ha] with x hx using h x hx
  obtain ⟨hs, _, _, hlim⟩ := hg
  have hbd (n : ℕ) : ENNReal.ofReal ((∫ x, f x ∂P) - a) ≤
      cap Ps (fun x => (hs n).integral x - g x) := by
    obtain ⟨hi, hz⟩ := elem_integral_mean hm (hs n)
    let d (x : Ω T) : ℝ := (f x - a - (hs n).integral x)⁺
    have hdi : Integrable d P := ((hf.sub (integrable_const a)).sub hi).pos_part
    have hd0 (x : Ω T) : 0 ≤ d x := le_max_right _ _
    have hd : ∀ᵐ x ∂P, ‖d x‖ₑ ≤ ‖(hs n).integral x - g x‖ₑ := by
      filter_upwards [hAE] with x hx
      rw [Real.enorm_eq_ofReal (hd0 x), Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (max_le (by linarith [neg_abs_le ((hs n).integral x - g x)])
        (abs_nonneg _))
    have hdint : (∫ x, f x ∂P) - a ≤ ∫ x, ‖d x‖ ∂P := by
      have hle := integral_mono ((hf.sub (integrable_const a)).sub hi) hdi.norm (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hd0 x)]
        exact le_max_left _ _)
      rwa [integral_sub' (hf.sub (integrable_const a)) hi, integral_sub' hf (integrable_const a),
        integral_const, probReal_univ, one_smul, hz, sub_zero] at hle
    calc
      _ ≤ ENNReal.ofReal (∫ x, ‖d x‖ ∂P) := ENNReal.ofReal_le_ofReal hdint
      _ = eLpNorm d 1 P := by rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm hdi]
      _ ≤ eLpNorm d 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hdi.aestronglyMeasurable
      _ ≤ _ := eLpNorm_le_cap hP hd
  exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (le_antisymm
    (ge_of_tendsto hlim (Eventually.of_forall hbd)) zero_le))

private theorem grid_interval {n : ℕ} {v : Fin (n + 2) → ℝ} (hv : StrictMono v)
    {a b : Fin (n + 2)} {s : ℝ} (hs : v a < s ∧ s ≤ v b) :
    ∃ i : Fin (n + 1), (a ≤ i.castSucc ∧ i.succ ≤ b) ∧ v i.castSucc < s ∧ s ≤ v i.succ := by
  let p (j : Fin (n + 2)) := s ≤ v j
  have he : ∃ j, p j := ⟨b, hs.2⟩
  let j := Fin.find p he
  have hj : s ≤ v j := Fin.find_spec he
  have haj : a < j := hv.lt_iff_lt.mp (hs.1.trans_le hj)
  let i : Fin (n + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
  have his : i.succ = j := Fin.ext (by simp [i]; omega)
  refine ⟨i, ⟨?_, ?_⟩, ?_, his ▸ hj⟩
  · have h := Fin.lt_def.mp haj
    exact Fin.le_def.mpr (by simp [i]; omega)
  · rw [his]
    exact Fin.find_le_of_pos he hs.2
  · apply lt_of_not_ge
    apply Fin.find_min he
    change i.castSucc < j
    rw [← his]
    exact Fin.castSucc_lt_succ

private theorem grid_indicator {n : ℕ} {v : Fin (n + 2) → ℝ} (hv : StrictMono v)
    (a b : Fin (n + 2)) (s : ℝ) :
    (∑ i : Fin (n + 1), if a ≤ i.castSucc ∧ i.succ ≤ b then
      (Set.Ioc (v i.castSucc) (v i.succ)).indicator (1 : ℝ → ℝ) s else 0) =
    (Set.Ioc (v a) (v b)).indicator (1 : ℝ → ℝ) s := by
  classical
  by_cases hs : s ∈ Set.Ioc (v a) (v b)
  · obtain ⟨i, hi, his⟩ := grid_interval hv hs
    rw [Finset.sum_eq_single i, Set.indicator_of_mem hs, if_pos hi, Set.indicator_of_mem (show s ∈ Set.Ioc (v i.castSucc) (v i.succ) from his)]
    · intro j _ hji
      by_cases hj : a ≤ j.castSucc ∧ j.succ ≤ b
      · rw [if_pos hj, Set.indicator_of_notMem]
        intro hjs
        have hjs' : v j.castSucc < s ∧ s ≤ v j.succ := hjs
        rcases lt_or_gt_of_ne hji with hjlt | hjgt
        · have h : j.succ ≤ i.castSucc := Fin.le_def.mpr (by
            have := Fin.lt_def.mp hjlt
            simp; omega)
          exact (his.1.not_ge (hjs'.2.trans (hv.monotone h)))
        · have h : i.succ ≤ j.castSucc := Fin.le_def.mpr (by
            have := Fin.lt_def.mp hjgt
            simp; omega)
          exact (hjs'.1.not_ge (his.2.trans (hv.monotone h)))
      · exact if_neg hj
    · simp
  · rw [Set.indicator_of_notMem hs]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : a ≤ i.castSucc ∧ i.succ ≤ b
    · rw [if_pos hi, Set.indicator_of_notMem]
      exact fun (hx : _ < s ∧ s ≤ _) => hs
        ⟨(hv.monotone hi.1).trans_lt hx.1, hx.2.trans (hv.monotone hi.2)⟩
    · exact if_neg hi

private theorem grid_increment {n : ℕ} (a b : Fin (n + 2)) (hab : a ≤ b)
    (F : Fin (n + 2) → ℝ) :
    (∑ i : Fin (n + 1), if a ≤ i.castSucc ∧ i.succ ≤ b then
      F i.succ - F i.castSucc else 0) = F b - F a := by
  classical
  let H (j : Fin (n + 2)) := F (max a (min j b))
  have hstep (i : Fin (n + 1)) : (if a ≤ i.castSucc ∧ i.succ ≤ b then
      F i.succ - F i.castSucc else 0) = H i.succ - H i.castSucc := by
    by_cases hi : a ≤ i.castSucc ∧ i.succ ≤ b
    · have h := Fin.castSucc_le_succ (i := i)
      simp [hi, H, min_eq_left (h.trans hi.2), max_eq_right (hi.1.trans h)]
    · rw [if_neg hi]
      by_cases hl : a ≤ i.castSucc
      · have hb : b ≤ i.castSucc := Fin.le_def.mpr (by
          have hh := Fin.le_def.not.mp (fun h => hi ⟨hl, h⟩)
          simpa using (show b.val ≤ i.val by simp at hh; omega))
        simp [H, min_eq_right hb, min_eq_right (hb.trans (Fin.castSucc_le_succ i))]
      · have ha : i.succ ≤ a := Fin.le_def.mpr (by
          have hh := Fin.le_def.not.mp hl
          simpa using (show i.val + 1 ≤ a.val by simp at hh; omega))
        simp [H, max_eq_left ((min_le_left _ _).trans ha),
          max_eq_left ((min_le_left _ _).trans ((Fin.castSucc_le_succ i).trans ha))]
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib]
  have heq : H 0 + (∑ i : Fin (n + 1), H i.succ) =
      (∑ i : Fin (n + 1), H i.castSucc) + H (Fin.last (n + 1)) :=
    (Fin.sum_univ_succ H).symm.trans (Fin.sum_univ_castSucc H)
  have heq' : (∑ i : Fin (n + 1), H i.succ) - (∑ i : Fin (n + 1), H i.castSucc) =
      H (Fin.last (n + 1)) - H 0 := by linarith
  rw [heq']
  simp [H, min_eq_right (Fin.le_last b), max_eq_right hab]

private def refineElem {T : ℝ} {n : ℕ} (h : ElemIntegrand T)
    (v : Fin (n + 2) → Set.Icc (0 : ℝ) T) (hv : StrictMono v)
    (v0 : (v 0 : ℝ) = 0) (vT : (v (Fin.last (n + 1)) : ℝ) = T)
    (p : Fin (h.N + 2) → Fin (n + 2)) (hp : ∀ j, v (p j) = h.t j) : ElemIntegrand T where
  N := n
  t := v
  mono := hv.monotone
  start := v0
  last := vT
  k i := ∑ j : Fin (h.N + 1), if p j.castSucc ≤ i.castSucc ∧ i.succ ≤ p j.succ then h.k j else 0
  meas i := by
    simp only [BoundedContinuousFunction.coe_sum]
    suffices hm : Measurable[canonFilt T (v i.castSucc)] (fun x => ∑ j : Fin (h.N + 1),
        (if p j.castSucc ≤ i.castSucc ∧ i.succ ≤ p j.succ then h.k j else 0) x) by
      convert hm using 1
      funext x
      exact Finset.sum_apply _ _ _
    refine Finset.measurable_fun_sum _ fun (j : Fin (h.N + 1)) _ => ?_
    split_ifs with hj
    · have hle : h.t j.castSucc ≤ v i.castSucc := hp _ ▸ hv.monotone hj.1
      exact (h.meas j).mono ((canonFilt T).mono hle) le_rfl
    · exact measurable_const

private theorem refineElem_proc {T : ℝ} {n : ℕ} (h : ElemIntegrand T)
    {v : Fin (n + 2) → Set.Icc (0 : ℝ) T} (hv : StrictMono v)
    (v0 : (v 0 : ℝ) = 0) (vT : (v (Fin.last (n + 1)) : ℝ) = T)
    {p : Fin (h.N + 2) → Fin (n + 2)} (hp : ∀ j, v (p j) = h.t j) :
    (refineElem h v hv v0 vT p hp).proc = h.proc := by
  funext s x
  have hv' : StrictMono (fun i => (v i : ℝ)) := fun _ _ hij => hv hij
  simp only [ElemIntegrand.proc, refineElem, BoundedContinuousFunction.coe_sum, Finset.sum_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← hp j.castSucc, ← hp j.succ]
  have hw := grid_indicator hv' (p j.castSucc) (p j.succ) s
  change (∑ i : Fin (n + 1), if p j.castSucc ≤ i.castSucc ∧ i.succ ≤ p j.succ then
    (Set.Ioc (v i.castSucc : ℝ) (v i.succ : ℝ)).indicator (fun _ => (1 : ℝ)) s else 0) =
    (Set.Ioc (v (p j.castSucc) : ℝ) (v (p j.succ) : ℝ)).indicator (fun _ => (1 : ℝ)) s at hw
  rw [← hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem refineElem_integral {T : ℝ} {n : ℕ} (h : ElemIntegrand T)
    {v : Fin (n + 2) → Set.Icc (0 : ℝ) T} (hv : StrictMono v)
    (v0 : (v 0 : ℝ) = 0) (vT : (v (Fin.last (n + 1)) : ℝ) = T)
    {p : Fin (h.N + 2) → Fin (n + 2)} (hp : ∀ j, v (p j) = h.t j) :
    (refineElem h v hv v0 vT p hp).integral = h.integral := by
  funext x
  simp only [ElemIntegrand.integral, refineElem, BoundedContinuousFunction.coe_sum, Finset.sum_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hab : p j.castSucc ≤ p j.succ := hv.le_iff_le.mp (by
    rw [hp, hp]; exact h.mono (Fin.castSucc_le_succ j))
  simp only [← hp j.castSucc, ← hp j.succ]
  rw [← grid_increment (p j.castSucc) (p j.succ) hab (fun i => B (v i) x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem elem_combine {T : ℝ} (hT : 0 < T) (h k : ElemIntegrand T) (r q : ℝ) :
    ∃ l : ElemIntegrand T, (∀ s x, l.proc s x = r * h.proc s x + q * k.proc s x) ∧
      ∀ x, l.integral x = r * h.integral x + q * k.integral x := by
  classical
  let U := Finset.univ.image h.t ∪ Finset.univ.image k.t
  let z : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let w : Set.Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  have hz : z = h.t 0 := Subtype.ext h.start.symm
  have hw : w = h.t (Fin.last (h.N + 1)) := Subtype.ext h.last.symm
  have hzw : z ≠ w := fun he => hT.ne (congrArg Subtype.val he)
  have hsub : {z, w} ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hz.symm⟩)
    · rw [Finset.mem_singleton] at hx
      subst x
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hw.symm⟩)
  have hc := Finset.card_le_card hsub
  have hcard : U.card = (U.card - 2) + 2 := by simp [hzw] at hc; omega
  let n := U.card - 2
  let v : Fin (n + 2) ↪o Set.Icc (0 : ℝ) T := U.orderEmbOfFin hcard
  have hv := v.strictMono
  have vz : (v 0 : ℝ) = 0 := by
    have hmem := hsub (show z ∈ ({z, w} : Finset _) by simp)
    obtain ⟨j, hj⟩ : z ∈ Set.range v := by rwa [Finset.range_orderEmbOfFin]
    exact le_antisymm (by simpa [hj, z] using (show (v 0 : ℝ) ≤ v j from hv.monotone (Fin.zero_le j))) (v 0).property.1
  have vw : (v (Fin.last (n + 1)) : ℝ) = T := by
    have hmem := hsub (show w ∈ ({z, w} : Finset _) by simp)
    obtain ⟨j, hj⟩ : w ∈ Set.range v := by rwa [Finset.range_orderEmbOfFin]
    exact le_antisymm (v _).property.2 (by
      simpa [hj, w] using (show (v j : ℝ) ≤ v (Fin.last (n + 1)) from hv.monotone (Fin.le_last j)))
  have hp (j : Fin (h.N + 2)) : ∃ i, v i = h.t j := by
    change h.t j ∈ Set.range v
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hk (j : Fin (k.N + 2)) : ∃ i, v i = k.t j := by
    change k.t j ∈ Set.range v
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  choose p hp using hp
  choose a ha using hk
  let H := refineElem h v hv vz vw p hp
  let K := refineElem k v hv vz vw a ha
  let l : ElemIntegrand T := {
    N := n
    t := v
    mono := hv.monotone
    start := vz
    last := vw
    k := fun i => r • H.k i + q • K.k i
    meas := fun i => (measurable_const.smul (H.meas i)).add (measurable_const.smul (K.meas i)) }
  refine ⟨l, ?_, ?_⟩
  · intro s x
    have heq : l.proc s x = r * H.proc s x + q * K.proc s x := by
      simp only [l, ElemIntegrand.proc, H, K, refineElem, coe_add, coe_smul, Pi.add_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; rfl
    rw [heq, refineElem_proc h hv vz vw hp, refineElem_proc k hv vz vw ha]
  · intro x
    have heq : l.integral x = r * H.integral x + q * K.integral x := by
      simp only [l, ElemIntegrand.integral, H, K, refineElem, coe_add, coe_smul, Pi.add_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; rfl
    rw [heq, refineElem_integral h hv vz vw hp, refineElem_integral k hv vz vw ha]

private def elemZero {T : ℝ} (hT : 0 ≤ T) : ElemIntegrand T where
  N := 0
  t := ![⟨0, le_rfl, hT⟩, ⟨T, hT, le_rfl⟩]
  mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hT | contradiction
  start := rfl
  last := rfl
  k := fun _ => 0
  meas := fun _ => measurable_const

private theorem inK_zero {T : ℝ} (hT : 0 ≤ T) (Ps : Set (Measure (Ω T)))
    (μU : StieltjesFunction ℝ) : InK Ps μU (fun _ => 0) := by
  refine ⟨fun _ => elemZero hT, ?_, ?_, ?_⟩
  · simp [elemZero, ElemIntegrand.proc]
  · intro ε hε
    exact ⟨0, fun _ _ _ _ => by simpa [normH] using hε⟩
  · simp [elemZero, ElemIntegrand.integral, cap_zero]

private theorem elem_proc_measurable {T : ℝ} (h : ElemIntegrand T) :
    Measurable (fun p : Ω T × ℝ => h.proc p.2 p.1) := by
  unfold ElemIntegrand.proc
  refine Finset.measurable_fun_sum _ fun (i : Fin (h.N + 1)) _ => ?_
  apply ((h.k i).continuous.measurable.comp measurable_fst).mul
  exact (measurable_const.indicator measurableSet_Ioc).comp measurable_snd

private theorem rpow_half_sq (a : ℝ≥0∞) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

private theorem normH_add {T : ℝ} (Ps : Set (Measure (Ω T))) (μU : StieltjesFunction ℝ)
    {f g : ℝ → Ω T → ℝ} (hf : Measurable (fun p : Ω T × ℝ => f p.2 p.1))
    (hg : Measurable (fun p : Ω T × ℝ => g p.2 p.1)) :
    normH Ps μU (fun s x => f s x + g s x) ≤ normH Ps μU f + normH Ps μU g := by
  let ν := μU.measure.restrict (Set.Ioc 0 T)
  unfold normH
  refine iSup₂_le fun P hP => ?_
  have hfm := hf.enorm
  have hgm := hg.enorm
  let F (x : Ω T) := (∫⁻ s, ‖f s x‖ₑ ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ)
  let G (x : Ω T) := (∫⁻ s, ‖g s x‖ₑ ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ)
  have hF : Measurable F := (hfm.pow_const _).lintegral_prod_right'.pow_const _
  have hG : Measurable G := (hgm.pow_const _).lintegral_prod_right'.pow_const _
  have hsquare (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have hpoint (x : Ω T) : ∫⁻ s, ‖f s x + g s x‖ₑ ^ (2 : ℕ) ∂ν ≤ (F x + G x) ^ (2 : ℕ) := by
    rw [← ENNReal.rpow_le_rpow_iff (z := 1 / 2) (by norm_num), rpow_half_sq]
    refine (ENNReal.rpow_le_rpow (lintegral_mono fun s =>
      pow_le_pow_left₀ zero_le (enorm_add_le (f s x) (g s x)) _) (by norm_num)).trans ?_
    exact l2_add ν (hfm.comp (measurable_prodMk_left (x := x))).aemeasurable
      (hgm.comp (measurable_prodMk_left (x := x))).aemeasurable
  calc
    _ ≤ (∫⁻ x, (F x + G x) ^ (2 : ℕ) ∂P) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_mono hpoint) (by norm_num)
    _ ≤ (∫⁻ x, F x ^ (2 : ℕ) ∂P) ^ (1 / 2 : ℝ) + (∫⁻ x, G x ^ (2 : ℕ) ∂P) ^ (1 / 2 : ℝ) :=
      l2_add P hF.aemeasurable hG.aemeasurable
    _ ≤ _ := by
      simp only [F, G, hsquare]
      exact add_le_add (le_iSup₂_of_le P hP le_rfl) (le_iSup₂_of_le P hP le_rfl)

private theorem normH_mul {T : ℝ} (Ps : Set (Measure (Ω T))) (μU : StieltjesFunction ℝ)
    (r : ℝ) (f : ℝ → Ω T → ℝ) :
    normH Ps μU (fun s x => r * f s x) = ‖r‖ₑ * normH Ps μU f := by
  have ht : ‖r‖ₑ ^ (2 : ℕ) ≠ ⊤ := by finiteness
  unfold normH
  simp_rw [enorm_mul, mul_pow, lintegral_const_mul' _ _ ht,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), rpow_half_sq,
    ENNReal.mul_iSup]

private theorem cap_mul_le {T : ℝ} (Ps : Set (Measure (Ω T))) (r : ℝ) (f : Ω T → ℝ) :
    cap Ps (fun x => r * f x) ≤ ‖r‖ₑ * cap Ps f := by
  by_cases hr : r = 0
  · simp [hr, cap_zero]
  have hr0 : ‖r‖ₑ ≠ 0 := by simpa using hr
  have hrt : ‖r‖ₑ ≠ ⊤ := by finiteness
  have ht : ‖r‖ₑ ^ (2 : ℕ) ≠ ⊤ := by finiteness
  change _ ≤ ‖r‖ₑ * (⨅ F, ⨅ (_ : LowerSemicontinuous F) (_ : ∀ x, ‖f x‖ₑ ≤ F x), capLsc Ps F)
  simp_rw [ENNReal.mul_iInf_of_ne hr0 hrt]
  refine le_iInf fun F => le_iInf fun hF => le_iInf fun hf => ?_
  have hls : LowerSemicontinuous (fun x => ‖r‖ₑ * F x) :=
    (ENNReal.continuous_const_mul hrt).comp_lowerSemicontinuous hF (fun _ _ h => mul_le_mul_right h _)
  refine (cap_le_majorant hls (fun x => by rw [enorm_mul]; exact mul_le_mul_right (hf x) _)).trans ?_
  rw [capLsc_eq _ _ hls, capLsc_eq _ _ hF]
  simp_rw [mul_pow, lintegral_const_mul' _ _ ht,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), rpow_half_sq, ENNReal.mul_iSup]
  exact le_rfl

private theorem inK_combine {T : ℝ} (hT : 0 < T) {Ps : Set (Measure (Ω T))}
    {μU : StieltjesFunction ℝ} {f g : Ω T → ℝ} (hf : InK Ps μU f) (hg : InK Ps μU g) (r q : ℝ) :
    InK Ps μU (fun x => r * f x + q * g x) := by
  obtain ⟨h, hh₀, hhC, hhL⟩ := hf
  obtain ⟨k, hk₀, hkC, hkL⟩ := hg
  choose l hl hli using fun n => elem_combine hT (h n) (k n) r q
  refine ⟨l, fun n s x hx => by simp [hl, hh₀ n s x hx, hk₀ n s x hx], ?_, ?_⟩
  · intro ε hε
    obtain ⟨e, he, heε⟩ : ∃ e : ℝ≥0∞, 0 < e ∧ e < ε := exists_between hε
    let c : ℝ≥0∞ := 1 + (‖r‖ₑ + ‖q‖ₑ)
    let δ : ℝ≥0∞ := e / c
    have hc : c ≠ 0 := by dsimp [c]; positivity
    have hct : c ≠ ⊤ := by dsimp [c]; finiteness
    have hδ : 0 < δ := ENNReal.div_pos he.ne' hct
    obtain ⟨N, hN⟩ := hhC δ hδ
    obtain ⟨M, hM⟩ := hkC δ hδ
    refine ⟨max N M, fun m hm n hn => ?_⟩
    let F (s : ℝ) (x : Ω T) := (h m).proc s x - (h n).proc s x
    let G (s : ℝ) (x : Ω T) := (k m).proc s x - (k n).proc s x
    have heq : (fun s x => (l m).proc s x - (l n).proc s x) = (fun s x => r * F s x + q * G s x) := by
      funext s x
      simp only [hl, F, G]
      ring
    rw [heq]
    have hF : Measurable (fun p : Ω T × ℝ => r * F p.2 p.1) :=
      measurable_const.mul ((elem_proc_measurable (h m)).sub (elem_proc_measurable (h n)))
    have hG : Measurable (fun p : Ω T × ℝ => q * G p.2 p.1) :=
      measurable_const.mul ((elem_proc_measurable (k m)).sub (elem_proc_measurable (k n)))
    refine (normH_add Ps μU hF hG).trans_lt ?_
    rw [normH_mul, normH_mul]
    calc
      _ ≤ ‖r‖ₑ * δ + ‖q‖ₑ * δ := add_le_add
        (mul_le_mul_right (hN m ((le_max_left ..).trans hm) n ((le_max_left ..).trans hn)).le _)
        (mul_le_mul_right (hM m ((le_max_right ..).trans hm) n ((le_max_right ..).trans hn)).le _)
      _ ≤ c * δ := by rw [← add_mul]; exact mul_le_mul_left (show ‖r‖ₑ + ‖q‖ₑ ≤ c from le_add_of_nonneg_left (zero_le : (0 : ℝ≥0∞) ≤ 1)) _
      _ = e := by rw [mul_comm]; exact ENNReal.div_mul_cancel hc hct
      _ < ε := heε
  · have hr : ‖r‖ₑ ≠ ⊤ := by finiteness
    have hq : ‖q‖ₑ ≠ ⊤ := by finiteness
    have hx := ((ENNReal.continuous_const_mul hr).tendsto 0).comp hhL
    have hy := ((ENNReal.continuous_const_mul hq).tendsto 0).comp hkL
    have hlim : Tendsto (fun n => ‖r‖ₑ * cap Ps (fun x => (h n).integral x - f x) +
        ‖q‖ₑ * cap Ps (fun x => (k n).integral x - g x)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using hx.add hy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun n => ?_
    have heq : (fun x => (l n).integral x - (r * f x + q * g x)) =
        (fun x => r * ((h n).integral x - f x) + q * ((k n).integral x - g x)) := by
      funext x
      rw [hli]
      ring
    rw [heq]
    exact (cap_add Ps _ _).trans (add_le_add (cap_mul_le Ps _ _) (cap_mul_le Ps _ _))

private theorem qs_all {T : ℝ} (Ps : Set (Measure (Ω T))) {Q : Ω T → Prop}
    (h : ∀ x, Q x) : QS Ps Q := by
  refine ⟨∅, ?_, fun x _ => h x⟩
  simpa [IsPolar, Set.indicator_empty] using cap_zero Ps

private theorem lam_le_const {T : ℝ} (hT : 0 ≤ T) (Ps : Set (Measure (Ω T)))
    (μU : StieltjesFunction ℝ) (f : Ω T →ᵇ ℝ) : Lam Ps μU f ≤ (‖f‖ : EReal) :=
  sInf_le ⟨‖f‖, rfl, fun _ => 0, inK_zero hT Ps μU, qs_all Ps fun x => by
    simpa using (le_abs_self (f x)).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)⟩

private theorem expectation_le_lam {T : ℝ} {Ps : Set (Measure (Ω T))} {P : Measure (Ω T)}
    (hP : P ∈ Ps) (hm : IsMartingaleMeasure P) (μU : StieltjesFunction ℝ) (f : Ω T →ᵇ ℝ) :
    ((∫ x, f x ∂P : ℝ) : EReal) ≤ Lam Ps μU f := by
  have := hm.1
  refine le_sInf ?_
  rintro _ ⟨a, rfl, g, hg, hdom⟩
  exact EReal.coe_le_coe_iff.mpr (integral_le_hedge_cost hP hm (f.integrable P) hg hdom)

private theorem almost_optimal_hedge {T : ℝ} {Ps : Set (Measure (Ω T))}
    {μU : StieltjesFunction ℝ} {f : Ω T → ℝ} {a : ℝ} (ha : Lam Ps μU f < (a : EReal)) :
    ∃ g, InK Ps μU g ∧ QS Ps (fun x => f x ≤ a + g x) := by
  obtain ⟨_, ⟨b, rfl, g, hg, A, hA, h⟩, hb⟩ := sInf_lt_iff.mp ha
  refine ⟨g, hg, A, hA, fun x hx => (h x hx).trans ?_⟩
  exact add_le_add_left (EReal.coe_lt_coe_iff.mp hb).le _

private theorem lam_combo_upper {T : ℝ} (hT : 0 < T) {Ps : Set (Measure (Ω T))}
    {μU : StieltjesFunction ℝ} {f g k : Ω T → ℝ} {a b r q : ℝ}
    (ha : Lam Ps μU f < (a : EReal)) (hb : Lam Ps μU g < (b : EReal))
    (hr : 0 ≤ r) (hq : 0 ≤ q) (h : ∀ x, k x ≤ r * f x + q * g x) :
    Lam Ps μU k ≤ ((r * a + q * b : ℝ) : EReal) := by
  obtain ⟨u, hu, A, hA, huA⟩ := almost_optimal_hedge ha
  obtain ⟨v, hv, D, hD, hvD⟩ := almost_optimal_hedge hb
  refine sInf_le ⟨r * a + q * b, rfl, fun x => r * u x + q * v x,
    inK_combine hT hu hv r q, A ∪ D, polar_union hA hD, fun x hx => ?_⟩
  have hn : x ∉ A ∧ x ∉ D := not_or.mp hx
  calc
    k x ≤ r * f x + q * g x := h x
    _ ≤ r * (a + u x) + q * (b + v x) := add_le_add
      (mul_le_mul_of_nonneg_left (huA x hn.1) hr) (mul_le_mul_of_nonneg_left (hvD x hn.2) hq)
    _ = _ := by ring

private theorem empty_lam {T : ℝ} (hT : 0 ≤ T) (μU : StieltjesFunction ℝ) (f : Ω T → ℝ) :
    Lam ∅ μU f = ⊥ := by
  have hcap : IsPolar (∅ : Set (Measure (Ω T))) (Set.univ : Set (Ω T)) := by
    apply le_antisymm _ zero_le
    refine (cap_le_majorant (F := fun _ => ⊤) lowerSemicontinuous_const (by simp)).trans ?_
    simp [capLsc, capCb]
  by_contra! hn
  have hp : ∃ a : ℝ, (a : EReal) < Lam ∅ μU f := by
    obtain ⟨x, hx, hx'⟩ := exists_between (bot_lt_iff_ne_bot.mpr hn)
    exact ⟨x.toReal, by rwa [EReal.coe_toReal (hx'.trans_le le_top).ne hx.ne']⟩
  obtain ⟨a, ha⟩ := hp
  exact ha.not_ge (sInf_le ⟨a, rfl, fun _ => 0, inK_zero hT ∅ μU, Set.univ, hcap, by simp⟩)

private theorem young_weights {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r q : ℝ, 0 ≤ r ∧ 0 ≤ q ∧ r * a + q * b = Real.sqrt a * Real.sqrt b ∧
      ∀ x y : ℝ, x * y ≤ r * x ^ 2 + q * y ^ 2 := by
  let A := Real.sqrt a
  let B := Real.sqrt b
  have hA : 0 < A := Real.sqrt_pos.2 ha
  have hB : 0 < B := Real.sqrt_pos.2 hb
  have hA2 : A ^ 2 = a := Real.sq_sqrt ha.le
  have hB2 : B ^ 2 = b := Real.sq_sqrt hb.le
  have hD : 0 < 2 * A * B := by positivity
  refine ⟨b / (2 * A * B), a / (2 * A * B), by positivity, by positivity, ?_, ?_⟩
  · field_simp [hD.ne', hA.ne', hB.ne']
    linear_combination -2 * b * hA2 - 2 * A ^ 2 * hB2
  · intro x y
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hD]
    nlinarith only [sq_nonneg (B * x - A * y), congrArg (fun z : ℝ => z * x ^ 2) hB2,
      congrArg (fun z : ℝ => z * y ^ 2) hA2]

end
end UncertainPricing.Superrep

open UncertainPricing.Superrep

theorem solution (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (_hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (_hHol : IsHolder T μU) (f g : Ω T →ᵇ ℝ) :
    Lam Ps μU (fun ω => f ω * g ω) * Lam Ps μU (fun ω => f ω * g ω) ≤
      Lam Ps μU (fun ω => f ω ^ 2) * Lam Ps μU (fun ω => g ω ^ 2) := by
  classical
  rcases Ps.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
  · simp only [empty_lam hT.le, EReal.bot_mul_bot, le_rfl]
  have hm := (hPs P hP).1
  have := hm.1
  let F := f ^ (2 : ℕ)
  let G := g ^ (2 : ℕ)
  let H := f * g
  change Lam Ps μU H * Lam Ps μU H ≤ Lam Ps μU F * Lam Ps μU G
  have hreal (k : Ω T →ᵇ ℝ) : ((Lam Ps μU k).toReal : EReal) = Lam Ps μU k :=
    EReal.coe_toReal ((lam_le_const hT.le Ps μU k).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (expectation_le_lam hP hm μU k)).ne'
  let a := (Lam Ps μU F).toReal
  let b := (Lam Ps μU G).toReal
  let c := (Lam Ps μU H).toReal
  have ha : 0 ≤ a := EReal.coe_le_coe_iff.mp (by
    rw [show (a : EReal) = Lam Ps μU F from hreal F]
    have hint : 0 ≤ ∫ x, F x ∂P := integral_nonneg fun x => by
      change 0 ≤ f x ^ (2 : ℕ)
      positivity
    exact (EReal.coe_le_coe_iff.mpr hint).trans (expectation_le_lam hP hm μU F))
  have hb : 0 ≤ b := EReal.coe_le_coe_iff.mp (by
    rw [show (b : EReal) = Lam Ps μU G from hreal G]
    have hint : 0 ≤ ∫ x, G x ∂P := integral_nonneg fun x => by
      change 0 ≤ g x ^ (2 : ℕ)
      positivity
    exact (EReal.coe_le_coe_iff.mpr hint).trans (expectation_le_lam hP hm μU G))
  rw [← hreal H, ← hreal F, ← hreal G, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  change c * c ≤ a * b
  have hbd (ε : ℝ) (hε : 0 < ε) : c * c ≤ (a + ε) * (b + ε) := by
    obtain ⟨r, q, hr, hq, hopt, h⟩ := young_weights (add_pos_of_nonneg_of_pos ha hε)
      (add_pos_of_nonneg_of_pos hb hε)
    have hF : Lam Ps μU F < ((a + ε : ℝ) : EReal) := by
      rw [← hreal F]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)
    have hG : Lam Ps μU G < ((b + ε : ℝ) : EReal) := by
      rw [← hreal G]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)
    have hup : c ≤ Real.sqrt (a + ε) * Real.sqrt (b + ε) := by
      apply EReal.coe_le_coe_iff.mp
      rw [show (c : EReal) = Lam Ps μU H from hreal H, ← hopt]
      exact lam_combo_upper hT hF hG hr hq (fun x => h (f x) (g x))
    have hdown : -(Real.sqrt (a + ε) * Real.sqrt (b + ε)) ≤ c := by
      have hn := lam_combo_upper (k := (⇑(-H) : Ω T → ℝ)) hT hF hG hr hq (fun x => by
        change -(f x * g x) ≤ r * f x ^ (2 : ℕ) + q * g x ^ (2 : ℕ)
        simpa only [neg_mul, even_two.neg_pow] using h (-f x) (g x))
      have hexp := EReal.coe_le_coe_iff.mp ((expectation_le_lam hP hm μU (-H)).trans (hopt ▸ hn))
      have hbase : (∫ x, H x ∂P) ≤ c := EReal.coe_le_coe_iff.mp ((expectation_le_lam hP hm μU H).trans_eq (hreal H).symm)
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at hexp
      linarith
    have hs := (sq_le_sq).mpr (show |c| ≤ |Real.sqrt (a + ε) * Real.sqrt (b + ε)| from by
      rw [abs_of_nonneg (show 0 ≤ Real.sqrt (a + ε) * Real.sqrt (b + ε) by positivity)]
      exact abs_le.mpr ⟨hdown, hup⟩)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hs
    simpa only [pow_two] using hs
  have hε := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun n : ℕ => (a + 1 / ((n : ℝ) + 1)) * (b + 1 / ((n : ℝ) + 1))) atTop (𝓝 (a * b)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hε).mul (tendsto_const_nhds.add hε)
  exact ge_of_tendsto hlim (Eventually.of_forall fun _ => hbd _ (by positivity))

