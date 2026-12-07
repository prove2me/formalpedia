-- Prove2me | solution 1 for id_law_vague_toolkit_away0
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T14:15:36.669792+00:00
-- url     : https://prove2.me/submissions/a421dad2-b398-44ac-9362-814aa9b6d23f

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Compactness.LocallyCompact

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology
open scoped NNReal ENNReal

/-! ## The compacts `K_m = [1/(m+1), m+1]` in `ℝ≥0` -/

/-- The compact intervals exhausting `(0, ∞)` from the inside. -/
noncomputable def vagueK (m : ℕ) : Set ℝ≥0 :=
  Set.Icc (1 / ((m : ℝ≥0) + 1)) ((m : ℝ≥0) + 1)

lemma vagueK_lo_pos (m : ℕ) : 0 < 1 / ((m : ℝ≥0) + 1) := by positivity

lemma vagueK_lo_le_hi (m : ℕ) :
    1 / ((m : ℝ≥0) + 1) ≤ (m : ℝ≥0) + 1 := by
  calc 1 / ((m : ℝ≥0) + 1) ≤ 1 := by
        apply div_le_self zero_le_one
        exact le_add_of_nonneg_left (Nat.cast_nonneg m)
    _ ≤ (m : ℝ≥0) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)

lemma vagueK_zero_not_mem (m : ℕ) : (0 : ℝ≥0) ∉ vagueK m := by
  intro h
  exact (vagueK_lo_pos m).not_ge h.1

lemma vagueK_mono : Monotone vagueK := by
  intro m n hmn x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hle : ((m : ℝ≥0) + 1) ≤ ((n : ℝ≥0) + 1) := by
    exact_mod_cast Nat.add_le_add_right hmn 1
  refine ⟨?_, ?_⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity : (0 : ℝ≥0) < (m : ℝ≥0) + 1) hle) hx1
  · exact le_trans hx2 hle

/-- Every compact interval `[a, b]` with `a > 0` sits inside some `K_m`. -/
lemma vagueK_covers {a b : ℝ≥0} (ha : 0 < a) : ∃ m : ℕ, Set.Icc a b ⊆ vagueK m := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max ((1 : ℝ) / (a : ℝ)) (b : ℝ))
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ (a : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    have hNa : (1 : ℝ) ≤ (N : ℝ) * (a : ℝ) := by
      have h := le_trans (le_max_left ((1 : ℝ) / (a : ℝ)) (b : ℝ)) hN
      rwa [div_le_iff₀ haR] at h
    nlinarith [hNa, haR, Nat.cast_nonneg (α := ℝ) N]
  have h2 : (b : ℝ) ≤ (N : ℝ) + 1 := by
    have h := le_trans (le_max_right ((1 : ℝ) / (a : ℝ)) (b : ℝ)) hN
    linarith
  refine ⟨N, fun x hx => ⟨?_, ?_⟩⟩
  · exact le_trans (by exact_mod_cast h1) hx.1
  · exact le_trans hx.2 (by exact_mod_cast h2)

/-! ## The clamp map `ℝ≥0 → ↥(K_m)` and the restricted measure -/

/-- Clamp a point of `ℝ≥0` into `K_m` (the identity on `K_m`). -/
noncomputable def vagueClamp (m : ℕ) (x : ℝ≥0) : ↥(vagueK m) :=
  ⟨min (max x (1 / ((m : ℝ≥0) + 1))) ((m : ℝ≥0) + 1),
    ⟨le_min (le_max_right _ _) (vagueK_lo_le_hi m), min_le_right _ _⟩⟩

lemma vagueClamp_continuous (m : ℕ) : Continuous (vagueClamp m) := by
  unfold vagueClamp
  exact Continuous.subtype_mk (by fun_prop) _

lemma vagueClamp_apply_mem (m : ℕ) {x : ℝ≥0} (hx : x ∈ vagueK m) :
    vagueClamp m x = ⟨x, hx⟩ := by
  apply Subtype.ext
  show min (max x (1 / ((m : ℝ≥0) + 1))) ((m : ℝ≥0) + 1) = x
  rw [max_eq_left hx.1, min_eq_left hx.2]

/-- The measure `ν` restricted to `K_m`, transported to the subtype `↥(K_m)`. -/
noncomputable def vagueRestr (ν : Measure ℝ≥0) (m : ℕ) : Measure ↥(vagueK m) :=
  (ν.restrict (vagueK m)).map (vagueClamp m)

lemma vagueRestr_mass (ν : Measure ℝ≥0) (m : ℕ) :
    vagueRestr ν m Set.univ = ν (vagueK m) := by
  simp only [vagueRestr, Measure.map_apply (vagueClamp_continuous m).measurable
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]

lemma vagueRestr_integral (ν : Measure ℝ≥0) (m : ℕ) (g : ↥(vagueK m) → ℝ)
    (hg : Continuous g) :
    ∫ x, g x ∂(vagueRestr ν m) = ∫ x in vagueK m, g (vagueClamp m x) ∂ν := by
  rw [vagueRestr, MeasureTheory.integral_map (vagueClamp_continuous m).measurable.aemeasurable
    hg.aestronglyMeasurable]

/-! ## Normalisation to a probability measure on `↥(K_m)` -/

/-- A canonical finiteness fact for restricted masses, from the uniform
bound. -/
lemma vagueFin (νₙ : ℕ → Measure ℝ≥0)
    (hbound : ∀ a : ℝ≥0, 0 < a → ∀ b : ℝ≥0, a ≤ b →
      ∃ C : ℝ≥0, ∀ n, (νₙ n) (Set.Icc a b) ≤ C)
    (n m : ℕ) : (νₙ n) (vagueK m) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hbound _ (vagueK_lo_pos m) _ (vagueK_lo_le_hi m)
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC n)

/-- The restricted measure normalised to a probability measure by padding
with a Dirac at the left endpoint: `P = (t + 1)⁻¹ • (ρ + δ_{lo})` where
`t = (ν K_m).toNNReal`. The `+1` keeps the normalisation uniform in `ν`
(no case split on `t = 0`), and the identity `(t + 1) • P = ρ + δ_{lo}`
is proved by `rfl`-unfolding, never by simp/unfold of an `if`-definition. -/
noncomputable def vagueProb (ν : Measure ℝ≥0) (m : ℕ) (hfin : ν (vagueK m) ≠ ⊤) :
    ProbabilityMeasure ↥(vagueK m) :=
  ⟨((ν (vagueK m)).toNNReal + 1)⁻¹ •
      (vagueRestr ν m + Measure.dirac (⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩ : ↥(vagueK m))), by
    have hne1 : ν (vagueK m) + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.one_ne_top⟩
    have hcoe : (((ν (vagueK m)).toNNReal + 1 : ℝ≥0) : ℝ≥0∞) = ν (vagueK m) + 1 := by
      rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal hfin]
    have hmass : (vagueRestr ν m +
        Measure.dirac (⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩ : ↥(vagueK m))) Set.univ
        = ν (vagueK m) + 1 := by
      rw [Measure.add_apply, vagueRestr_mass]
      congr 1
      exact measure_univ
    rw [isProbabilityMeasure_iff, Measure.smul_apply, hmass, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_inv (ne_of_gt (show (0 : ℝ≥0) < (ν (vagueK m)).toNNReal + 1 by positivity)),
      hcoe]
    exact ENNReal.inv_mul_cancel
      (show (0 : ℝ≥0∞) < ν (vagueK m) + 1 by positivity).ne' hne1⟩

/-- Undoing the normalisation: `(t + 1) • P = ρ + δ_{lo}`. Proved by an
`rfl` unfolding of `vagueProb` (delta, not the equational lemma) and
`ENNReal` arithmetic, so no `simp`/`unfold` of the definition is used. -/
lemma vagueProb_add (ν : Measure ℝ≥0) (m : ℕ) (hfin : ν (vagueK m) ≠ ⊤) :
    ((ν (vagueK m)).toNNReal + 1) • (vagueProb ν m hfin : Measure ↥(vagueK m))
      = vagueRestr ν m + Measure.dirac (⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩ : ↥(vagueK m)) := by
  ext s hs
  have hP : (vagueProb ν m hfin : Measure ↥(vagueK m))
      = ((ν (vagueK m)).toNNReal + 1)⁻¹ •
        (vagueRestr ν m + Measure.dirac (⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩ : ↥(vagueK m))) := rfl
  rw [Measure.smul_apply, hP, Measure.smul_apply, Measure.add_apply, smul_smul,
    mul_inv_cancel₀ (ne_of_gt (show (0 : ℝ≥0) < (ν (vagueK m)).toNNReal + 1 by positivity)),
    one_smul]

/-! ## One simultaneous extraction for all `m` (product-space diagonal) -/

/-- Simultaneous extraction: one subsequence `φ` such that, for every `m`,
the normalised restricted measures converge weakly and the restricted masses
converge. The product over `m` of the compact metrizable spaces
`ProbabilityMeasure ↥(K_m) × [0, C_m]` is compact and first-countable, so a
single `CompactSpace.tendsto_subseq` does the diagonal. -/
lemma vague_extraction (νₙ : ℕ → Measure ℝ≥0)
    (hbound : ∀ a : ℝ≥0, 0 < a → ∀ b : ℝ≥0, a ≤ b →
      ∃ C : ℝ≥0, ∀ n, (νₙ n) (Set.Icc a b) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ P : ∀ m : ℕ, ProbabilityMeasure ↥(vagueK m), ∃ tm : ∀ m : ℕ, ℝ,
        (∀ m, 0 ≤ tm m) ∧
        (∀ m, Tendsto (fun n => vagueProb (νₙ (φ n)) m (vagueFin νₙ hbound (φ n) m)) atTop (𝓝 (P m))) ∧
        (∀ m, Tendsto (fun n => ((νₙ (φ n)) (vagueK m)).toReal) atTop (𝓝 (tm m))) := by
  have hC0 : ∀ m : ℕ, ∃ C : ℝ≥0, ∀ n, (νₙ n) (vagueK m) ≤ C :=
    fun m => hbound _ (vagueK_lo_pos m) _ (vagueK_lo_le_hi m)
  choose C hC using hC0
  haveI : ∀ m : ℕ, CompactSpace ↥(vagueK m) :=
    fun m => isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : ∀ m : ℕ, CompactSpace ↥(Set.Icc (0 : ℝ) ((C m : ℝ≥0) : ℝ)) :=
    fun m => isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : ∀ m : ℕ, CompactSpace (ProbabilityMeasure ↥(vagueK m)) :=
    fun m => inferInstance
  haveI : ∀ m : ℕ, CompactSpace (ProbabilityMeasure ↥(vagueK m) ×
      ↥(Set.Icc (0 : ℝ) ((C m : ℝ≥0) : ℝ))) :=
    fun m => inferInstance
  obtain ⟨xlim, φ, hφ, hlim⟩ :=
    CompactSpace.tendsto_subseq (X := ∀ m : ℕ, ProbabilityMeasure ↥(vagueK m) ×
      ↥(Set.Icc (0 : ℝ) ((C m : ℝ≥0) : ℝ)))
      (fun n m => (vagueProb (νₙ n) m (vagueFin νₙ hbound n m),
        ⟨((νₙ n) (vagueK m)).toReal,
          ⟨ENNReal.toReal_nonneg, by
            have h1 : ((νₙ n) (vagueK m)).toReal ≤ ((C m : ℝ≥0) : ℝ) := by
              rw [← ENNReal.coe_toReal (C m)]
              exact (ENNReal.toReal_le_toReal
                (ne_top_of_le_ne_top ENNReal.coe_ne_top (hC m n)) ENNReal.coe_ne_top).mpr
                (hC m n)
            exact h1⟩⟩))
  refine ⟨φ, hφ, fun m => (xlim m).1, fun m => ((xlim m).2 : ℝ),
    fun m => (xlim m).2.2.1, ?_, ?_⟩
  · intro m
    exact (continuous_fst.tendsto (xlim m)).comp (tendsto_pi_nhds.mp hlim m)
  · intro m
    exact ((continuous_subtype_val.tendsto ((xlim m).2)).comp
      (continuous_snd.tendsto (xlim m))).comp (tendsto_pi_nhds.mp hlim m)

/-! ## Per-compact integral convergence -/

/-- On each `K_m`, the restricted integrals converge: the mass factor tends
to `tm m` and the normalised integrals tend to the integral against `P m`. -/
lemma vagueRestr_tendsto (νₙ : ℕ → Measure ℝ≥0) (φ : ℕ → ℕ)
    (P : ∀ m : ℕ, ProbabilityMeasure ↥(vagueK m)) (tm : ∀ m : ℕ, ℝ)
    (htm0 : ∀ m, 0 ≤ tm m)
    (hbound : ∀ a : ℝ≥0, 0 < a → ∀ b : ℝ≥0, a ≤ b →
      ∃ C : ℝ≥0, ∀ n, (νₙ n) (Set.Icc a b) ≤ C)
    (hP : ∀ m, Tendsto (fun n => vagueProb (νₙ (φ n)) m (vagueFin νₙ hbound (φ n) m)) atTop (𝓝 (P m)))
    (htm : ∀ m, Tendsto (fun n => ((νₙ (φ n)) (vagueK m)).toReal) atTop (𝓝 (tm m)))
    (m : ℕ) (g : ↥(vagueK m) → ℝ) (hg : Continuous g) :
    Tendsto (fun n => ∫ x, g x ∂(vagueRestr (νₙ (φ n)) m)) atTop
      (𝓝 ((tm m + 1) * ∫ x, g x ∂(P m : Measure ↥(vagueK m))
        - g ⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩)) := by
  haveI : CompactSpace ↥(vagueK m) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C, hC⟩ := hbound _ (vagueK_lo_pos m) _ (vagueK_lo_le_hi m)
  have h1 : ∀ n, ∫ x, g x ∂(vagueRestr (νₙ (φ n)) m)
      = (((νₙ (φ n)) (vagueK m)).toReal + 1) *
          ∫ x, g x ∂(vagueProb (νₙ (φ n)) m (vagueFin νₙ hbound (φ n) m) : Measure ↥(vagueK m))
        - g ⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩ := by
    intro n
    have hadd := vagueProb_add (νₙ (φ n)) m (vagueFin νₙ hbound (φ n) m)
    have hint1 : Integrable g (vagueRestr (νₙ (φ n)) m) := by
      haveI : IsFiniteMeasure (vagueRestr (νₙ (φ n)) m) := ⟨by
        rw [vagueRestr_mass]
        exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top ENNReal.coe_ne_top (hC (φ n)))⟩
      exact BoundedContinuousFunction.integrable _
        (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)
    have hint2 : Integrable g (Measure.dirac (⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩ : ↥(vagueK m)) :
        Measure ↥(vagueK m)) :=
      BoundedContinuousFunction.integrable _
        (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)
    have hInt : ∫ x, g x ∂((((νₙ (φ n)) (vagueK m)).toNNReal + 1) •
        (vagueProb (νₙ (φ n)) m (vagueFin νₙ hbound (φ n) m) : Measure ↥(vagueK m)))
        = ∫ x, g x ∂(vagueRestr (νₙ (φ n)) m)
          + g ⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩ := by
      rw [hadd, integral_add_measure hint1 hint2, integral_dirac]
    have hSmul : ∫ x, g x ∂((((νₙ (φ n)) (vagueK m)).toNNReal + 1) •
        (vagueProb (νₙ (φ n)) m (vagueFin νₙ hbound (φ n) m) : Measure ↥(vagueK m)))
        = (((νₙ (φ n)) (vagueK m)).toReal + 1) *
          ∫ x, g x ∂(vagueProb (νₙ (φ n)) m (vagueFin νₙ hbound (φ n) m) : Measure ↥(vagueK m)) := by
      have hcoe : ((((νₙ (φ n)) (vagueK m)).toNNReal + 1 : ℝ≥0) : ℝ≥0∞)
          = (νₙ (φ n)) (vagueK m) + 1 := by
        rw [ENNReal.coe_add, ENNReal.coe_one,
          ENNReal.coe_toNNReal (vagueFin νₙ hbound (φ n) m)]
      rw [← MeasureTheory.Measure.coe_nnreal_smul, integral_smul_measure, hcoe,
        ENNReal.toReal_add (vagueFin νₙ hbound (φ n) m) ENNReal.one_ne_top,
        ENNReal.toReal_one, smul_eq_mul]
    rw [hSmul] at hInt
    linarith [hInt]
  have hlim : Tendsto (fun n => ∫ x, g x ∂(vagueRestr (νₙ (φ n)) m)) atTop
      (𝓝 ((tm m + 1) * ∫ x, g x ∂(P m : Measure ↥(vagueK m))
        - g ⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩)) := by
    have hPint : Tendsto (fun n =>
        ∫ x, g x ∂(vagueProb (νₙ (φ n)) m (vagueFin νₙ hbound (φ n) m) : Measure ↥(vagueK m)))
        atTop (𝓝 (∫ x, g x ∂(P m : Measure ↥(vagueK m)))) := by
      have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hP m))
        (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)
      simpa only [BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk] using h
    have htm1 : Tendsto (fun n => ((νₙ (φ n)) (vagueK m)).toReal + 1) atTop
        (𝓝 (tm m + 1)) := (htm m).add_const 1
    have hsub := (htm1.mul hPint).sub_const (g ⟨1 / ((m : ℝ≥0) + 1), ⟨le_rfl, vagueK_lo_le_hi m⟩⟩)
    exact hsub.congr (fun n => (h1 n).symm)
  exact hlim

/-! ## Extension by zero to `ℝ≥0` and the Riesz functional -/

/-- A compactly supported continuous function on `(0, ∞)`, extended by `0`
to all of `ℝ≥0`. -/
noncomputable def vagueExt0 (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) : ℝ≥0 → ℝ :=
  fun z => if h : 0 < z then g ⟨z, h⟩ else 0

lemma vagueExt0_apply_pos (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) {z : ℝ≥0} (hz : 0 < z) :
    vagueExt0 g z = g ⟨z, hz⟩ := by
  show (if h : 0 < z then g ⟨z, h⟩ else 0) = g ⟨z, hz⟩
  rw [dif_pos hz]

lemma vagueExt0_apply_zero (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) : vagueExt0 g 0 = 0 := by
  show (if h : 0 < (0 : ℝ≥0) then g ⟨0, h⟩ else 0) = 0
  rw [dif_neg (lt_irrefl (0 : ℝ≥0))]

/-- Every `g ∈ C_c((0, ∞))` is supported inside some `K_m`. -/
lemma vague_cover (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) :
    ∃ m : ℕ, tsupport g ⊆ Subtype.val ⁻¹' (vagueK m) := by
  by_cases hempty : tsupport g = ∅
  · exact ⟨0, by rw [hempty]; exact Set.empty_subset _⟩
  · have hne : (tsupport g).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
    have hts : IsCompact (tsupport g) := g.hasCompactSupport
    obtain ⟨x0, hx0, hx0min⟩ := hts.exists_isMinOn hne
      continuous_subtype_val.continuousOn
    obtain ⟨x1, hx1, hx1max⟩ := hts.exists_isMaxOn hne
      continuous_subtype_val.continuousOn
    obtain ⟨m, hm⟩ := vagueK_covers (a := x0.val) (b := x1.val) x0.2
    refine ⟨m, fun x hx => hm ⟨?_, ?_⟩⟩
    · exact (isMinOn_iff.mp hx0min) x hx
    · exact (isMaxOn_iff.mp hx1max) x hx

/-- The support of `g` sits inside an interval `[a, b]` away from `0`. -/
lemma vague_bounds (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) :
    ∃ a b : ℝ≥0, 0 < a ∧ a ≤ b ∧
      ∀ x : ↥(Set.Ioi (0 : ℝ≥0)), x ∈ tsupport g → x.val ∈ Set.Icc a b := by
  by_cases hempty : tsupport g = ∅
  · exact ⟨1, 1, one_pos, le_rfl,
      fun x hx => by rw [hempty] at hx; exact absurd hx (Set.notMem_empty x)⟩
  · have hne : (tsupport g).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
    have hts : IsCompact (tsupport g) := g.hasCompactSupport
    obtain ⟨x0, hx0, hx0min⟩ := hts.exists_isMinOn hne
      continuous_subtype_val.continuousOn
    obtain ⟨x1, hx1, hx1max⟩ := hts.exists_isMaxOn hne
      continuous_subtype_val.continuousOn
    refine ⟨x0.val, x1.val, x0.2, ?_, fun x hx => ⟨?_, ?_⟩⟩
    · exact (isMaxOn_iff.mp hx1max) x0 hx0
    · exact (isMinOn_iff.mp hx0min) x hx
    · exact (isMaxOn_iff.mp hx1max) x hx

lemma vagueExt0_continuousOn (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) {a : ℝ≥0} (ha : 0 < a)
    (b : ℝ≥0) : ContinuousOn (vagueExt0 g) (Set.Icc a b) := by
  rw [continuousOn_iff_continuous_restrict]
  have hF : Continuous (fun y : ↥(Set.Icc a b) =>
      (⟨y.1, lt_of_lt_of_le ha (Set.mem_Icc.mp y.2).1⟩ : ↥(Set.Ioi (0 : ℝ≥0)))) :=
    Continuous.subtype_mk continuous_subtype_val _
  have hEq : Set.domRestrict (Set.Icc a b) (vagueExt0 g) =
      g ∘ (fun y : ↥(Set.Icc a b) =>
        (⟨y.1, lt_of_lt_of_le ha (Set.mem_Icc.mp y.2).1⟩ : ↥(Set.Ioi (0 : ℝ≥0)))) := by
    funext y
    show vagueExt0 g (y : ℝ≥0) = g ⟨y.1, lt_of_lt_of_le ha (Set.mem_Icc.mp y.2).1⟩
    rw [vagueExt0_apply_pos g (lt_of_lt_of_le ha (Set.mem_Icc.mp y.2).1)]
  rw [hEq]
  exact g.1.continuous.comp hF

lemma vagueExt0_support_subset (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) {a b : ℝ≥0}
    (ha : 0 < a)
    (hab : ∀ x : ↥(Set.Ioi (0 : ℝ≥0)), x ∈ tsupport g → x.val ∈ Set.Icc a b) :
    Function.support (vagueExt0 g) ⊆ Set.Icc a b := by
  intro z hz
  have hzpos : 0 < z := by
    by_contra h
    have hzz : z = 0 := le_antisymm (not_lt.mp h) z.2
    subst hzz
    have hz0 := Function.mem_support.mp hz
    rw [vagueExt0_apply_zero] at hz0
    exact hz0 rfl
  have hmem : (⟨z, hzpos⟩ : ↥(Set.Ioi (0 : ℝ≥0))) ∈ tsupport g := by
    apply subset_tsupport
    rw [Function.mem_support, ← vagueExt0_apply_pos g hzpos]
    exact Function.mem_support.mp hz
  exact hab _ hmem

lemma vagueExt0_integrable (ν : Measure ℝ≥0) (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ)
    {a b : ℝ≥0} (ha : 0 < a)
    (hab : ∀ x : ↥(Set.Ioi (0 : ℝ≥0)), x ∈ tsupport g → x.val ∈ Set.Icc a b)
    (hfin : ν (Set.Icc a b) ≠ ⊤) :
    Integrable (vagueExt0 g) ν := by
  rw [← integrableOn_iff_integrable_of_support_subset (vagueExt0_support_subset g ha hab)]
  exact (vagueExt0_continuousOn g ha b).integrableOn_of_subset_isCompact isCompact_Icc
    measurableSet_Icc (Set.Subset.refl _) hfin

/-- The integral of the extension against `ν` is the integral of the
restriction against the restricted measure on `K_m`. -/
lemma vagueExt0_integral_restr (ν : Measure ℝ≥0) (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ)
    (m : ℕ) (hcover : tsupport g ⊆ Subtype.val ⁻¹' (vagueK m)) :
    ∫ z, vagueExt0 g z ∂ν =
      ∫ x : ↥(vagueK m),
        g ⟨x.val, lt_of_lt_of_le (vagueK_lo_pos m) (Set.mem_Icc.mp x.2).1⟩ ∂(vagueRestr ν m) := by
  have hcont : Continuous (fun x : ↥(vagueK m) =>
      g ⟨x.val, lt_of_lt_of_le (vagueK_lo_pos m) (Set.mem_Icc.mp x.2).1⟩) :=
    g.1.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have key : ∫ x : ↥(vagueK m),
        g ⟨x.val, lt_of_lt_of_le (vagueK_lo_pos m) (Set.mem_Icc.mp x.2).1⟩ ∂(vagueRestr ν m)
      = ∫ x in vagueK m,
        (fun x : ↥(vagueK m) =>
          g ⟨x.val, lt_of_lt_of_le (vagueK_lo_pos m) (Set.mem_Icc.mp x.2).1⟩)
          (vagueClamp m x) ∂ν :=
    vagueRestr_integral ν m _ hcont
  rw [key]
  have hcongr : ∫ x in vagueK m,
        (fun x : ↥(vagueK m) => g ⟨x.val, lt_of_lt_of_le (vagueK_lo_pos m) (Set.mem_Icc.mp x.2).1⟩)
          (vagueClamp m x) ∂ν
      = ∫ x in vagueK m, vagueExt0 g x ∂ν := by
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards with x
    intro hx
    rw [vagueClamp_apply_mem m hx, vagueExt0_apply_pos g
      (lt_of_lt_of_le (vagueK_lo_pos m) (Set.mem_Icc.mp hx).1)]
  rw [hcongr, ← integral_indicator (show MeasurableSet (vagueK m) from measurableSet_Icc)]
  congr 1
  funext z
  by_cases hz : z ∈ vagueK m
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz]
    by_cases hzpos : 0 < z
    · have hnot : (⟨z, hzpos⟩ : ↥(Set.Ioi (0 : ℝ≥0))) ∉ tsupport g := by
        intro hmem
        exact hz (hcover hmem)
      rw [vagueExt0_apply_pos g hzpos]
      by_contra hne
      exact hnot (subset_tsupport _ (Function.mem_support.mpr hne))
    · have hzz : z = 0 := le_antisymm (not_lt.mp hzpos) z.2
      subst hzz
      rw [vagueExt0_apply_zero]

/-- The value of the Riesz functional on `g`: the limit mass plus one times
the integral of `g` against the limit probability measure on `K_{cover g}`,
minus the value of `g` at the left endpoint (the Dirac padding). -/
noncomputable def vagueLimVal (νₙ : ℕ → Measure ℝ≥0) (φ : ℕ → ℕ)
    (P : ∀ m : ℕ, ProbabilityMeasure ↥(vagueK m)) (tm : ∀ m : ℕ, ℝ)
    (cover : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ → ℕ)
    (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) : ℝ :=
  (tm (cover g) + 1) * ∫ x : ↥(vagueK (cover g)),
    g ⟨x.val, lt_of_lt_of_le (vagueK_lo_pos (cover g)) x.2.1⟩
      ∂(P (cover g) : Measure ↥(vagueK (cover g)))
    - g ⟨1 / (((cover g : ℝ≥0)) + 1), vagueK_lo_pos (cover g)⟩

/-- The defining property of the functional: it is the limit of the integrals
of the extension against the subsequence. -/
lemma vagueLimVal_eq_lim (νₙ : ℕ → Measure ℝ≥0) (φ : ℕ → ℕ)
    (P : ∀ m : ℕ, ProbabilityMeasure ↥(vagueK m)) (tm : ∀ m : ℕ, ℝ)
    (htm0 : ∀ m, 0 ≤ tm m)
    (hbound : ∀ a : ℝ≥0, 0 < a → ∀ b : ℝ≥0, a ≤ b →
      ∃ C : ℝ≥0, ∀ n, (νₙ n) (Set.Icc a b) ≤ C)
    (hP : ∀ m, Tendsto (fun n => vagueProb (νₙ (φ n)) m (vagueFin νₙ hbound (φ n) m)) atTop (𝓝 (P m)))
    (htm : ∀ m, Tendsto (fun n => ((νₙ (φ n)) (vagueK m)).toReal) atTop (𝓝 (tm m)))
    (cover : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ → ℕ)
    (hcover : ∀ g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ,
      tsupport g ⊆ Subtype.val ⁻¹' (vagueK (cover g)))
    (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) :
    Tendsto (fun n => ∫ z, vagueExt0 g z ∂(νₙ (φ n))) atTop
      (𝓝 (vagueLimVal νₙ φ P tm cover g)) := by
  have hconv := vagueRestr_tendsto νₙ φ P tm htm0 hbound hP htm (cover g)
    (fun x : ↥(vagueK (cover g)) =>
      g ⟨x.val, lt_of_lt_of_le (vagueK_lo_pos (cover g)) x.2.1⟩)
    (g.1.continuous.comp (Continuous.subtype_mk continuous_subtype_val
      (fun x => lt_of_lt_of_le (vagueK_lo_pos (cover g)) x.2.1)))
  exact hconv.congr (fun n => (vagueExt0_integral_restr (νₙ (φ n)) g (cover g) (hcover g)).symm)

/-! ## Main theorem: the corrected vague toolkit -/

theorem solution (νₙ : ℕ → Measure ℝ≥0)
    (hbound : ∀ a : ℝ≥0, 0 < a → ∀ b : ℝ≥0, a ≤ b →
      ∃ C : ℝ≥0, ∀ n, (νₙ n) (Set.Icc a b) ≤ C) :
    ∃ ν : Measure ℝ≥0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ν {0} = 0 ∧
      ∀ f : ℝ≥0 → ℝ, Continuous f → HasCompactSupport f →
        (∃ a : ℝ≥0, 0 < a ∧ ∀ z, z < a → f z = 0) →
        Tendsto (fun n => ∫ z, f z ∂(νₙ (φ n))) atTop (𝓝 (∫ z, f z ∂ν)) := by
  obtain ⟨φ, hφ, P, tm, htm0, hP, htm⟩ := vague_extraction νₙ hbound
  choose cover hcover using (fun g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ => vague_cover g)
  have hΛlim : ∀ g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ,
      Tendsto (fun n => ∫ z, vagueExt0 g z ∂(νₙ (φ n))) atTop
        (𝓝 (vagueLimVal νₙ φ P tm cover g)) :=
    fun g => vagueLimVal_eq_lim νₙ φ P tm htm0 hbound hP htm cover hcover g
  have hint : ∀ (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ) (n : ℕ),
      Integrable (vagueExt0 g) (νₙ (φ n)) := by
    intro g n
    obtain ⟨a, b, ha, hab_le, hab⟩ := vague_bounds g
    obtain ⟨C, hC⟩ := hbound a ha b hab_le
    exact vagueExt0_integrable (νₙ (φ n)) g ha hab
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (hC (φ n)))
  have hadd : ∀ (g h : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ)
      (x : ↥(Set.Ioi (0 : ℝ≥0))), (g + h) x = g x + h x := fun _ _ _ => rfl
  have hsmul : ∀ (c : ℝ) (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ)
      (x : ↥(Set.Ioi (0 : ℝ≥0))), (c • g) x = c * g x := fun _ _ _ => rfl
  have hΛadd : ∀ g h : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ,
      vagueLimVal νₙ φ P tm cover (g + h)
        = vagueLimVal νₙ φ P tm cover g + vagueLimVal νₙ φ P tm cover h := by
    intro g h
    have hsum : ∀ n, ∫ z, vagueExt0 (g + h) z ∂(νₙ (φ n))
        = ∫ z, vagueExt0 g z ∂(νₙ (φ n)) + ∫ z, vagueExt0 h z ∂(νₙ (φ n)) := by
      intro n
      have hfg : vagueExt0 (g + h) = vagueExt0 g + vagueExt0 h := by
        funext z
        by_cases hz : 0 < z
        · rw [Pi.add_apply, vagueExt0_apply_pos _ hz, vagueExt0_apply_pos _ hz,
            vagueExt0_apply_pos _ hz]
          exact hadd g h _
        · have hzz : z = 0 := le_antisymm (not_lt.mp hz) z.2
          subst hzz
          rw [Pi.add_apply, vagueExt0_apply_zero, vagueExt0_apply_zero,
            vagueExt0_apply_zero, add_zero]
      rw [hfg]
      simp only [Pi.add_apply]
      exact integral_add (hint g n) (hint h n)
    have h2 := (hΛlim g).add (hΛlim h)
    rw [← funext hsum] at h2
    exact tendsto_nhds_unique (hΛlim (g + h)) h2
  have hΛsmul : ∀ (c : ℝ) (g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ),
      vagueLimVal νₙ φ P tm cover (c • g) = c * vagueLimVal νₙ φ P tm cover g := by
    intro c g
    have hsm : ∀ n, ∫ z, vagueExt0 (c • g) z ∂(νₙ (φ n))
        = c * ∫ z, vagueExt0 g z ∂(νₙ (φ n)) := by
      intro n
      have hfg : vagueExt0 (c • g) = c • vagueExt0 g := by
        funext z
        by_cases hz : 0 < z
        · rw [Pi.smul_apply, vagueExt0_apply_pos _ hz, vagueExt0_apply_pos _ hz]
          exact hsmul c g _
        · have hzz : z = 0 := le_antisymm (not_lt.mp hz) z.2
          subst hzz
          rw [Pi.smul_apply, vagueExt0_apply_zero, vagueExt0_apply_zero, smul_zero]
      rw [hfg]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact MeasureTheory.integral_const_mul c (vagueExt0 g)
    have h2 := (hΛlim g).const_mul c
    rw [← funext hsm] at h2
    exact tendsto_nhds_unique (hΛlim (c • g)) h2
  have hΛpos : ∀ g : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ,
      0 ≤ g → 0 ≤ vagueLimVal νₙ φ P tm cover g := by
    intro g hg
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hΛlim g)
    filter_upwards with n
    apply integral_nonneg
    intro z
    by_cases hz : 0 < z
    · rw [vagueExt0_apply_pos g hz]
      exact hg ⟨z, hz⟩
    · have hzz : z = 0 := le_antisymm (not_lt.mp hz) z.2
      subst hzz
      exact le_of_eq (vagueExt0_apply_zero g).symm
  let lin : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ →ₗ[ℝ] ℝ :=
    { toFun := vagueLimVal νₙ φ P tm cover,
      map_add' := hΛadd,
      map_smul' := fun c g => by simpa using hΛsmul c g }
  let ord : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ →o ℝ :=
    { toFun := vagueLimVal νₙ φ P tm cover,
      monotone' := by
        intro g h hgh
        have hsub : vagueLimVal νₙ φ P tm cover (h - g)
            = vagueLimVal νₙ φ P tm cover h - vagueLimVal νₙ φ P tm cover g := by
          have hadd' := hΛadd g (h - g)
          have hEq : g + (h - g) = h := by rw [add_comm g (h - g), sub_add_cancel]
          rw [hEq] at hadd'
          linarith [hadd']
        have hpos := hΛpos (h - g) (sub_nonneg.mpr hgh)
        linarith [hsub, hpos] }
  let Λ : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ →ₚ[ℝ] ℝ := { lin, ord with }
  haveI : LocallyCompactSpace ↥(Set.Ioi (0 : ℝ≥0)) := isOpen_Ioi.locallyCompactSpace
  refine ⟨(RealRMK.rieszMeasure Λ).map Subtype.val, φ, hφ, ?_, ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton 0)]
    have hempty : Subtype.val ⁻¹' ({0} : Set ℝ≥0) =
        (∅ : Set ↥(Set.Ioi (0 : ℝ≥0))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact x.2.ne'
    rw [hempty, measure_empty]
  · intro f hfcont hfsupp ⟨a, ha, hfa⟩
    have htsub : IsCompact (tsupport f) := hfsupp
    obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, tsupport f ⊆ Set.Icc a M := by
      have hsub1 : tsupport f ⊆ Set.Ici a := by
        show closure (Function.support f) ⊆ Set.Ici a
        apply closure_minimal _ isClosed_Ici
        intro z hz
        rw [Function.mem_support] at hz
        by_contra hle
        exact hz (hfa z (not_le.mp hle))
      by_cases hempty : tsupport f = ∅
      · exact ⟨a, by rw [hempty]; exact Set.empty_subset _⟩
      · have hne : (tsupport f).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨x1, hx1, hx1max⟩ := htsub.exists_isMaxOn hne continuous_id.continuousOn
        exact ⟨x1, fun z hz => ⟨hsub1 hz, (isMaxOn_iff.mp hx1max) z hz⟩⟩
    let fX : CompactlySupportedContinuousMap ↥(Set.Ioi (0 : ℝ≥0)) ℝ :=
      ⟨⟨fun x => f x.val, hfcont.comp continuous_subtype_val⟩, by
        have hsub : tsupport (fun x : ↥(Set.Ioi (0 : ℝ≥0)) => f x.val) ⊆
            Subtype.val ⁻¹' (Set.Icc a M) := by
          intro x hx
          have hx2 : x.val ∈ tsupport f := by
            have h1 : tsupport (fun x : ↥(Set.Ioi (0 : ℝ≥0)) => f x.val) ⊆
                Subtype.val ⁻¹' (tsupport f) := by
              apply closure_minimal _ ((isClosed_tsupport f).preimage continuous_subtype_val)
              intro y hy
              exact subset_tsupport _ (show y.val ∈ Function.support f from hy)
            exact h1 hx
          exact hM hx2
        have hcomp : IsCompact (Subtype.val ⁻¹' (Set.Icc a M) :
            Set ↥(Set.Ioi (0 : ℝ≥0))) := by
          have himg : Subtype.val ⁻¹' (Set.Icc a M) =
              (fun y : ↥(Set.Icc a M) =>
                (⟨y.val, lt_of_lt_of_le ha y.2.1⟩ : ↥(Set.Ioi (0 : ℝ≥0)))) '' Set.univ := by
            ext x
            simp only [Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
            constructor
            · intro hx
              exact ⟨⟨x.val, hx⟩, by apply Subtype.ext; rfl⟩
            · rintro ⟨y, rfl⟩
              exact y.2
          rw [himg]
          exact isCompact_univ.image
            (Continuous.subtype_mk continuous_subtype_val _)
        exact IsCompact.of_isClosed_subset hcomp (isClosed_tsupport _) hsub⟩
    have hInt : ∫ z, f z ∂((RealRMK.rieszMeasure Λ).map Subtype.val)
        = vagueLimVal νₙ φ P tm cover fX := by
      have h1 : ∫ z, f z ∂((RealRMK.rieszMeasure Λ).map Subtype.val)
          = ∫ x : ↥(Set.Ioi (0 : ℝ≥0)), f x.val ∂(RealRMK.rieszMeasure Λ) :=
        MeasureTheory.integral_map measurable_subtype_coe.aemeasurable
          hfcont.aestronglyMeasurable
      rw [h1]
      show ∫ x : ↥(Set.Ioi (0 : ℝ≥0)), fX x ∂(RealRMK.rieszMeasure Λ) = _
      rw [RealRMK.integral_rieszMeasure]
      rfl
    have hext : vagueExt0 fX = f := by
      funext z
      by_cases hz : 0 < z
      · rw [vagueExt0_apply_pos fX hz]
        rfl
      · have hzz : z = 0 := le_antisymm (not_lt.mp hz) z.2
        subst hzz
        rw [vagueExt0_apply_zero]
        exact (hfa 0 ha).symm
    have hlim := hΛlim fX
    rw [hext] at hlim
    rw [← hInt] at hlim
    exact hlim
