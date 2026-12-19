-- Prove2me | solution 1 for PlaceboDiscontinuity.theorem_2_score_clt
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:48.309478+00:00
-- url     : https://prove2.me/submissions/c654e74a-6044-45e1-84de-07518ccd7aef
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
import Theorems.hex_64.hex_ab.Thm_PlaceboDiscontinuity_theorem_2_score_consistency
import Theorems.hex_76.hex_26.Thm_PlaceboDiscontinuity_theorem_2_score_array_clt
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

namespace SCsk

/-- The distribution function of a law without an atom at `x` is continuous at `x`. -/
theorem cdf_continuousAt (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (hx : μ {x} = 0) :
    ContinuousAt (cdf μ) x := by
  have hmono : Monotone (cdf μ) := monotone_cdf μ
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
  have hs := (cdf μ).measure_singleton x
  rw [measure_cdf, hx] at hs
  have hr : Function.rightLim (cdf μ) x = cdf μ x := (cdf μ).rightLim_eq x
  have hl : Function.leftLim (cdf μ) x ≤ cdf μ x := hmono.leftLim_le le_rfl
  have h0 : cdf μ x - Function.leftLim (cdf μ) x ≤ 0 := ENNReal.ofReal_eq_zero.mp hs.symm
  rw [hr]; linarith

theorem gauss_noatom (V x : ℝ) (h : 0 < V ∨ x ≠ 0) :
    gaussianReal 0 V.toNNReal {x} = 0 := by
  rcases h with h | h
  · have : V.toNNReal ≠ 0 := by simpa using h
    have := nullSingletonClass_gaussianReal (μ := 0) this
    exact measure_singleton (μ := gaussianReal 0 V.toNNReal) x
  · by_cases hV : V.toNNReal = 0
    · rw [hV, gaussianReal_zero_var]
      simp [h.symm]
    · have := nullSingletonClass_gaussianReal (μ := 0) hV
      exact measure_singleton (μ := gaussianReal 0 V.toNNReal) x

/-- Slutsky's lemma (additive form, outer probabilities). -/
theorem slutsky {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S A : ℕ → Ω → ℝ) (V : ℝ) (hS : ConvInDistNormal P S V) (hA : ConvInProb P A 0) :
    ConvInDistNormal P (fun n ω => S n ω + A n ω) V := by
  refine ⟨hS.1, fun x hx => ?_⟩
  set F := cdf (gaussianReal 0 V.toNNReal)
  have hcont : ContinuousAt F x := cdf_continuousAt _ x (gauss_noatom V x hx)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ0, hδ0, hF⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (by linarith)
  obtain ⟨δ, hδ, hδ0', hδx⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ0 ∧ (0 < V ∨ (x + δ ≠ 0 ∧ x - δ ≠ 0)) := by
    rcases hx with hV | hx0
    · exact ⟨δ0 / 2, by linarith, by linarith, Or.inl hV⟩
    · have hxa : 0 < |x| := abs_pos.mpr hx0
      set δ := min (δ0 / 2) (|x| / 2) with hδdef
      have hδp : 0 < δ := lt_min (by linarith) (by positivity)
      have hδx : δ < |x| := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨δ, hδp, lt_of_le_of_lt (min_le_left _ _) (by linarith), Or.inr ⟨?_, ?_⟩⟩
      · intro h0
        have : x = -δ := by linarith
        rw [this, abs_neg, abs_of_pos hδp] at hδx; linarith
      · intro h0
        have : x = δ := by linarith
        rw [this, abs_of_pos hδp] at hδx; linarith
  have hxp : 0 < V ∨ x + δ ≠ 0 := by rcases hδx with h | h; exact Or.inl h; exact Or.inr h.1
  have hxm : 0 < V ∨ x - δ ≠ 0 := by rcases hδx with h | h; exact Or.inl h; exact Or.inr h.2
  have hup := Metric.tendsto_atTop.mp (hS.2 (x + δ) hxp) (η / 4) (by linarith)
  have hlo := Metric.tendsto_atTop.mp (hS.2 (x - δ) hxm) (η / 4) (by linarith)
  have hAr : Tendsto (fun n => (P {ω | δ ≤ |A n ω - 0|}).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hA δ hδ)
    simpa [Function.comp_def] using this
  have ha := Metric.tendsto_atTop.mp hAr (η / 4) (by linarith)
  obtain ⟨N1, hN1⟩ := hup
  obtain ⟨N2, hN2⟩ := hlo
  obtain ⟨N3, hN3⟩ := ha
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have h3 := hN3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  rw [Real.dist_eq] at h1 h2 h3
  rw [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h3
  have hFp := hF (show dist (x + δ) x < δ0 by rw [Real.dist_eq]; simp [abs_of_pos hδ]; exact hδ0')
  have hFm := hF (show dist (x - δ) x < δ0 by rw [Real.dist_eq]; simp [abs_of_pos hδ]; exact hδ0')
  rw [Real.dist_eq] at hFp hFm
  have hsub1 : {ω | S n ω + A n ω ≤ x} ⊆ {ω | S n ω ≤ x + δ} ∪ {ω | δ ≤ |A n ω - 0|} := by
    intro ω hω
    by_cases h : δ ≤ |A n ω - 0|
    · exact Or.inr h
    · left
      simp only [sub_zero, not_le] at h
      have := (abs_lt.mp h).1
      simp only [mem_setOf_eq] at hω ⊢; linarith
  have hsub2 : {ω | S n ω ≤ x - δ} ⊆ {ω | S n ω + A n ω ≤ x} ∪ {ω | δ ≤ |A n ω - 0|} := by
    intro ω hω
    by_cases h : δ ≤ |A n ω - 0|
    · exact Or.inr h
    · left
      simp only [sub_zero, not_le] at h
      have := (abs_lt.mp h).2
      simp only [mem_setOf_eq] at hω ⊢; linarith
  have hm1 : (P {ω | S n ω + A n ω ≤ x}).toReal ≤
      (P {ω | S n ω ≤ x + δ}).toReal + (P {ω | δ ≤ |A n ω - 0|}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono hsub1).trans (measure_union_le _ _))
  have hm2 : (P {ω | S n ω ≤ x - δ}).toReal ≤
      (P {ω | S n ω + A n ω ≤ x}).toReal + (P {ω | δ ≤ |A n ω - 0|}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono hsub2).trans (measure_union_le _ _))
  rw [Real.dist_eq]
  rw [abs_lt] at h1 h2 hFp hFm ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hFp.1, hFp.2, hFm.1, hFm.2]

/-- Tightness from convergence in distribution of `Y` and `−Y` to a normal law. -/
theorem tight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Y : ℕ → Ω → ℝ) (V : ℝ) (hY : ConvInDistNormal P Y V)
    (hY' : ConvInDistNormal P (fun n ω => -Y n ω) V) (η : ℝ) (hη : 0 < η) :
    ∃ Mb > 0, ∀ᶠ n in atTop, P {ω | Mb ≤ |Y n ω|} ≤ ENNReal.ofReal η := by
  set F := cdf (gaussianReal 0 V.toNNReal)
  -- choose `M` with `F(-M) < η/4`
  have hev : ∀ᶠ y in atBot, F y < η / 4 :=
    (tendsto_cdf_atBot (gaussianReal 0 V.toNNReal)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨y0, hy0⟩ := Filter.eventually_atBot.mp hev
  set Mb := max 1 (-y0) with hMb
  have hMpos : 0 < Mb := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hFM : F (-Mb) < η / 4 := hy0 _ (by rw [hMb]; linarith [le_max_right 1 (-y0)])
  have hc : 0 < V ∨ -Mb ≠ 0 := Or.inr (by linarith)
  have h1 := (hY.2 (-Mb) hc).eventually (gt_mem_nhds (show F (-Mb) < η / 2 by linarith))
  have h2 := (hY'.2 (-Mb) hc).eventually (gt_mem_nhds (show F (-Mb) < η / 2 by linarith))
  refine ⟨Mb, hMpos, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  have hsub : {ω | Mb ≤ |Y n ω|} ⊆ {ω | Y n ω ≤ -Mb} ∪ {ω | -Y n ω ≤ -Mb} := by
    intro ω hω
    simp only [mem_setOf_eq] at hω
    rcases le_abs'.mp hω with h | h
    · left; simp only [mem_setOf_eq]; linarith
    · right; simp only [mem_setOf_eq]; linarith
  calc P {ω | Mb ≤ |Y n ω|} ≤ P {ω | Y n ω ≤ -Mb} + P {ω | -Y n ω ≤ -Mb} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        gcongr
        · exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by linarith)).mpr hn1.le
        · exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by linarith)).mpr hn2.le
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-- `o_p(1) · O_p(1) = o_p(1)`. -/
theorem mul_tight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A Y : ℕ → Ω → ℝ) (hA : ConvInProb P A 0)
    (hY : ∀ η : ℝ, 0 < η → ∃ Mb > 0, ∀ᶠ n in atTop, P {ω | Mb ≤ |Y n ω|} ≤ ENNReal.ofReal η) :
    ConvInProb P (fun n ω => A n ω * Y n ω) 0 := by
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  by_cases het : e = ⊤
  · exact Eventually.of_forall fun _ => het ▸ le_top
  have hepos : 0 < e.toReal := ENNReal.toReal_pos he.ne' het
  obtain ⟨Mb, hMb, hev⟩ := hY (e.toReal / 2) (by linarith)
  have hA' := (ENNReal.tendsto_nhds_zero.mp (hA (δ / Mb) (div_pos hδ hMb)))
    (ENNReal.ofReal (e.toReal / 2)) (by simp; linarith)
  filter_upwards [hev, hA'] with n h1 h2
  have hsub : {ω | δ ≤ |A n ω * Y n ω - 0|} ⊆ {ω | Mb ≤ |Y n ω|} ∪ {ω | δ / Mb ≤ |A n ω - 0|} := by
    intro ω hω
    simp only [mem_setOf_eq, sub_zero] at hω ⊢
    by_contra hcon
    simp only [mem_union, mem_setOf_eq, not_or, not_le] at hcon
    have : |A n ω * Y n ω| < δ := by
      rw [abs_mul]
      calc |A n ω| * |Y n ω| ≤ |A n ω| * Mb := mul_le_mul_of_nonneg_left hcon.1.le (abs_nonneg _)
        _ < δ / Mb * Mb := mul_lt_mul_of_pos_right hcon.2 hMb
        _ = δ := div_mul_cancel₀ δ hMb.ne'
    linarith
  calc P {ω | δ ≤ |A n ω * Y n ω - 0|} ≤ P {ω | Mb ≤ |Y n ω|} + P {ω | δ / Mb ≤ |A n ω - 0|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (e.toReal / 2) + ENNReal.ofReal (e.toReal / 2) := add_le_add h1 h2
    _ = e := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        simp [ENNReal.ofReal_toReal het]

/-- Sums of `o_p(1)` terms. -/
theorem add_op {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : ℕ → Ω → ℝ) (hA : ConvInProb P A 0) (hB : ConvInProb P B 0) :
    ConvInProb P (fun n ω => A n ω + B n ω) 0 := by
  intro δ hδ
  have h := (hA (δ / 2) (by linarith)).add (hB (δ / 2) (by linarith))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_setOf_eq, sub_zero] at hω ⊢
  by_contra hcon
  simp only [mem_union, mem_setOf_eq, not_or, not_le, sub_zero] at hcon
  have := abs_add_le (A n ω) (B n ω)
  linarith

theorem sum_op {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Finset ι)
    (A : ι → ℕ → Ω → ℝ) (hA : ∀ c ∈ s, ConvInProb P (A c) 0) :
    ConvInProb P (fun n ω => ∑ c ∈ s, A c n ω) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro δ hδ
    simp only [Finset.sum_empty, sub_zero, abs_zero]
    rw [show {ω : Ω | δ ≤ (0:ℝ)} = ∅ by ext; simp; linarith]
    simp
  | insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    exact add_op P _ _ (hA c (Finset.mem_insert_self _ _))
      (ih fun c' hc' => hA c' (Finset.mem_insert_of_mem hc'))

end SCsk

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε) (hsharp : M.IsSharp ε)
    (hinv : (∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det ∧
      IsUnit (O.Psi2 K s).det) ∧ IsUnit (O.Gamma2 K Side.plus).det) :
    ConvInDistNormal P (fun n ω =>
        (tuningAt K O.dstar ch cb n).sHatP γ (path X ω) n ⬝ᵥ
            ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XP (tuningAt K O.dstar ch cb n) g γ (X i ω)) +
          (tuningAt K O.dstar ch cb n).sHatM (path X ω) n ⬝ᵥ
            ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XM (tuningAt K O.dstar ch cb n) g γ (X i ω)))
      (O.Vvar K ch cb g γ) := by
  haveI : IsProbabilityMeasure P := hc.sample.1
  classical
  set XPn : ℕ → Ω → XIdxP q → ℝ := fun n ω =>
    (Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XP (tuningAt K O.dstar ch cb n) g γ (X i ω)
  set XMn : ℕ → Ω → XIdxM q → ℝ := fun n ω =>
    (Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XM (tuningAt K O.dstar ch cb n) g γ (X i ω)
  have hclt := theorem_2_score_array_clt M O P X ε Zε K ch cb g γ hc hsharp
  have hcons := theorem_2_score_consistency M O P X ε Zε K ch cb g γ hc hui hsharp hinv
  set sp := O.sP K (ch / cb) γ
  set sm := O.sM K (ch / cb)
  -- main term
  have hL : ConvInDistNormal P (fun n ω => sp ⬝ᵥ XPn n ω + sm ⬝ᵥ XMn n ω) (O.Vvar K ch cb g γ) :=
    hclt sp sm
  -- tightness of the coordinates
  have htP (c : XIdxP q) := by
    refine SCsk.tight P (fun n ω => XPn n ω c) (O.SigmaXP K (ch / cb) g γ c c) ?_ ?_
    · convert hclt (Pi.single c 1) 0 using 1
      · funext n ω; simp [XPn, single_dotProduct]
      · simp [single_dotProduct]
    · convert hclt (Pi.single c (-1)) 0 using 1
      · funext n ω; simp [XPn, single_dotProduct]
      · simp [single_dotProduct]
  have htM (c : XIdxM q) := by
    refine SCsk.tight P (fun n ω => XMn n ω c) (O.SigmaXM K (ch / cb) g γ c c) ?_ ?_
    · convert hclt 0 (Pi.single c 1) using 1
      · funext n ω; simp [XMn, single_dotProduct]
      · simp [single_dotProduct]
    · convert hclt 0 (Pi.single c (-1)) using 1
      · funext n ω; simp [XMn, single_dotProduct]
      · simp [single_dotProduct]
  -- remainder
  have hR : ConvInProb P (fun n ω =>
      ∑ c, ((tuningAt K O.dstar ch cb n).sHatP γ (path X ω) n c - sp c) * XPn n ω c +
      ∑ c, ((tuningAt K O.dstar ch cb n).sHatM (path X ω) n c - sm c) * XMn n ω c) 0 := by
    refine SCsk.add_op P _ _ (SCsk.sum_op P _ _ fun c _ => ?_) (SCsk.sum_op P _ _ fun c _ => ?_)
    · refine SCsk.mul_tight P _ _ ?_ (htP c)
      intro δ hδ; simpa using hcons.1 c δ hδ
    · refine SCsk.mul_tight P _ _ ?_ (htM c)
      intro δ hδ; simpa using hcons.2 c δ hδ
  have hsum := SCsk.slutsky P _ _ _ hL hR
  have key : ∀ {ι : Type} [Fintype ι] (u v w : ι → ℝ),
      u ⬝ᵥ w = v ⬝ᵥ w + ∑ i, (u i - v i) * w i := by
    intro ι _ u v w
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  convert hsum using 3 with n ω
  rw [key ((tuningAt K O.dstar ch cb n).sHatP γ (path X ω) n) sp,
    key ((tuningAt K O.dstar ch cb n).sHatM (path X ω) n) sm]
  ring
