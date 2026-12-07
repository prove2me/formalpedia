-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.conservative_from_grey_on_negative_branch
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:21:48.336863+00:00
-- url     : https://prove2.me/submissions/fb79dee8-ab0c-49a5-9bf4-b8d064e75422

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Theorems.hex_bc.hex_ef.Thm_Kyprianou_Ch10_Grey_continuous_path_crosses_strip_on_subinterval
import Theorems.hex_66.hex_6b.Thm_Kyprianou_Ch10_Grey_flow_separation_on_nonzero_strip

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

/-- A uniform bound on all positive lower cutoffs bounds the full
extended integral down to zero. No integrability at zero is assumed. -/
private theorem boundedTruncations (g : ℝ → ℝ≥0∞) {b : ℝ} (C : ℝ≥0∞)
    (h : ∀ a : ℝ, 0 < a → a < b → (∫⁻ x in Ioc a b, g x) ≤ C) :
    (∫⁻ x in Ioc 0 b, g x) ≤ C := by
  let J := {q : ℚ // 0 < q ∧ (q : ℝ) < b}
  let S : J → Set ℝ := fun q => Ioc (q.1 : ℝ) b
  have hd : Directed (· ⊆ ·) S := by
    intro q r
    have hlo : 0 < min q.1 r.1 := lt_min q.2.1 r.2.1
    have hhi : ((min q.1 r.1 : ℚ) : ℝ) < b :=
      (by exact_mod_cast (min_le_left q.1 r.1) : ((min q.1 r.1 : ℚ) : ℝ) ≤ (q.1 : ℝ)).trans_lt q.2.2
    let z : J := ⟨min q.1 r.1,hlo,hhi⟩
    refine ⟨z, ?_, ?_⟩
    · exact Ioc_subset_Ioc_left (by exact_mod_cast min_le_left q.1 r.1)
    · exact Ioc_subset_Ioc_left (by exact_mod_cast min_le_right q.1 r.1)
  have hcover : (⋃ q : J, S q) = Ioc (0 : ℝ) b := by
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq⟩ := mem_iUnion.mp hx
      exact ⟨(by exact_mod_cast q.2.1 : (0 : ℝ) < (q.1 : ℝ)).trans hq.1, hq.2⟩
    · intro hx
      obtain ⟨q,hq0,hqx⟩ := exists_rat_btwn hx.1
      let q' : J := ⟨q,by exact_mod_cast hq0,hqx.trans_le hx.2⟩
      exact mem_iUnion.mpr ⟨q',hqx,hx.2⟩
  rw [← hcover, setLIntegral_iUnion_of_directed g hd]
  exact iSup_le fun q => h _ (by exact_mod_cast q.2.1) q.2.2

/-- Divergence at zero prevents the actual zero-parameter cumulant from
leaving zero on the negative-mechanism branch. -/
private theorem zeroCumulantOfGrey (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hGrey : GreyNearZeroDivergence T)
    (ε : ℝ) (hε : 0 < ε)
    (hψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc 0 ε))
    (hneg : ∀ v ∈ Ioc (0 : ℝ) ε, Mechanism.psi T (Real.toNNReal v) < 0)
    (t : ℝ) (ht : 0 ≤ t) : u t 0 = 0 := by
  by_contra hn
  have hp : 0 < u t 0 := lt_of_le_of_ne (hu.2 t ht 0).1 (Ne.symm hn)
  let b := min ε (u t 0)
  have hb : 0 < b := lt_min hε hp
  have hbε : b ≤ ε := min_le_left .. 
  have hbval : b ≤ u t 0 := min_le_right ..
  have hf : ContinuousOn (fun r => u r 0) (Icc 0 t) := by
    intro r hr
    exact ((hu.2 r hr.1 0).2.continuousWithinAt).mono fun _ h => h.1
  let g := fun v : ℝ => reciprocalAbsMechanism T (Real.toNNReal v)
  have hbound (a : ℝ) (ha : 0 < a) (hab : a < b) : (∫⁻ v in Ioc a b, g v) ≤ ENNReal.ofReal t := by
    have h₀ : u 0 0 ≤ a := by rw [hu.1 0, NNReal.coe_zero]; exact ha.le
    obtain ⟨s,r,hs,hsr,hrt,hsa,hrb,hstrip⟩ :=
      Kyprianou.Ch10.Grey.continuous_path_crosses_strip_on_subinterval
        (fun r => u r 0) ht hf h₀ hab hbval
    have hsψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc a b) :=
      hψ.mono (Icc_subset_Icc ha.le hbε)
    have hsn (v : ℝ) (hv : v ∈ Icc a b) : Mechanism.psi T (Real.toNNReal v) < 0 :=
      hneg v ⟨ha.trans_le hv.1,hv.2.trans hbε⟩
    have hsep := Kyprianou.Ch10.Grey.flow_separation_on_nonzero_strip T u hu 0
      hab.le hs hsr.le hsψ (fun v hv => (hsn v hv).ne) hstrip
    rw [hsa,hrb] at hsep
    let f := fun v : ℝ => (-Mechanism.psi T (Real.toNNReal v))⁻¹
    have hcont : ContinuousOn f (Icc a b) :=
      hsψ.neg.inv₀ (fun v hv => neg_ne_zero.mpr (hsn v hv).ne)
    have hint : IntegrableOn f (Ioc a b) :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hpos : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact inv_nonneg.mpr (neg_nonneg.mpr (hsn v (Ioc_subset_Icc_self hv)).le)
    calc
      (∫⁻ v in Ioc a b, g v) = ∫⁻ v in Ioc a b, ENNReal.ofReal (f v) := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro v hv
        have hvn := hsn v (Ioc_subset_Icc_self hv)
        simp [g, f, reciprocalAbsMechanism, hvn.ne, abs_of_neg hvn, one_div]
      _ = ENNReal.ofReal (∫ v in Ioc a b, f v) :=
        (ofReal_integral_eq_lintegral_ofReal hint hpos).symm
      _ = ENNReal.ofReal (r-s) := by rw [← intervalIntegral.integral_of_le hab.le]; exact congrArg ENNReal.ofReal hsep
      _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal ((sub_le_self r hs).trans hrt)
  have hbIntegral := boundedTruncations g (ENNReal.ofReal t) hbound
  have hb' : 0 < Real.toNNReal b := Real.toNNReal_pos.mpr hb
  have hInf := hGrey (Real.toNNReal b) hb'
  rw [Real.coe_toNNReal _ hb.le] at hInf
  change (∫⁻ v in Ioc (0 : ℝ) b, g v) = ⊤ at hInf
  exact ENNReal.ofReal_ne_top (top_unique (hInf ▸ hbIntegral))

/-- On the negative branch, the near-zero Grey divergence criterion is
sufficient for conservativeness of the original population. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hT : HasIdentifiedMechanism Y T)
    (hGrey : GreyNearZeroDivergence T) (ε : ℝ) (hε : 0 < ε)
    (hψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc 0 ε))
    (hneg : ∀ v ∈ Ioc (0 : ℝ) ε, Mechanism.psi T (Real.toNNReal v) < 0) :
    ConservativePopulation Y := by
  obtain ⟨u,hu,hlap⟩ := hT
  intro x t
  have hu0 := zeroCumulantOfGrey T u hu hGrey ε hε hψ hneg (t : ℝ) t.coe_nonneg
  have hv : laplace Y x t 0 = 1 := by
    rw [hlap,hu0]
    simp [expNegMass]
  have hm : MeasurableSet {ω | Y.process t ω ≠ ⊤} :=
    (Y.measurable_coordinate t (measurableSet_singleton (⊤ : Mass))).compl
  have hEq : (fun ω => expNegMass 0 (Y.process t ω)) =
      Set.indicator {ω | Y.process t ω ≠ ⊤} (1 : Ω → Mass) := by
    funext ω
    by_cases hfin : Y.process t ω = ⊤ <;> simp [hfin,expNegMass]
  rwa [laplace,hEq,lintegral_indicator_one hm] at hv
