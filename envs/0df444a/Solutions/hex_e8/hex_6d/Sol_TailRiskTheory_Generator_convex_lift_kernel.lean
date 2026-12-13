-- Prove2me | solution 1 for TailRiskTheory.Generator.convex_lift_kernel
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-13T08:31:34.10992+00:00
-- url     : https://prove2.me/submissions/6fdec984-97b6-4c48-a9b5-2b48b35f09f1

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
import Definitions.hex_25.hex_0e.Def_StochasticOrders_Convex_ConvexOrder
import Theorems.hex_e2.hex_a9.Thm_TailRiskSharing_VaRTail_exists_quantile_uniform

/-!
# Direct proof of `TailRiskTheory.Generator.cxmonotone_lift_kernel` (unconditional)

Given `A ≺cx B` in `L∞` on an atomless probability space and `0 < p < 1`, we build
`p`-tail representatives `Xp`, `Yp` (mixture reading: `distFn A = tailDistFn Xp`) that
remain in convex order. The representatives are comonotonic quantile realizations of the
common-level mixture laws `μ_X = p·δ_c + (1−p)·law(X)`, `c = min (essInf A) (essInf B)`,
composed with a single uniform `U` (platform theorem
`TailRiskSharing.VaRTail.exists_quantile_uniform`). Since
`E[φ(Xp)] = p·φ(c) + (1−p)·E[φ(A)]` and similarly for `Yp`, the order `A ≺cx B` is
preserved. No independence hypothesis is needed for the `≺cx` leg — only a common bottom
level and the expectation split.

Banked infrastructure (quantile Galois adjunction, `distFn`/`essInfRV` calculus,
`mixMeasure`) is inlined verbatim below from `actuarial_work/tailrisk/attempt_1i/infra/`
(Mathlib `0df444a`); the level-generalized mixture realization and the assembly are new.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TailRiskQ

variable {μ : Measure ℝ}

/-- The generalized inverse CDF (quantile) of a real measure. -/
noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  sInf {y : ℝ | u ≤ cdf μ y}

private lemma bddBelow_superlevel (u : ℝ) (hu : 0 < u) :
    BddBelow {y : ℝ | u ≤ cdf μ y} := by
  have hEv : ∀ᶠ x in atBot, cdf μ x ∈ Iio u :=
    (tendsto_cdf_atBot μ) (isOpen_Iio.mem_nhds hu)
  rcases (eventually_atBot.1 hEv) with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro y hy
  exact le_of_not_gt (fun hya : y < a => by
    have hcy : cdf μ y < u := ha y (le_of_lt hya)
    exact (not_le_of_gt hcy) hy)

private lemma nonempty_superlevel (u : ℝ) (hu : u < 1) :
    ({y : ℝ | u ≤ cdf μ y} : Set ℝ).Nonempty := by
  have hEv : ∀ᶠ x in atTop, cdf μ x ∈ Ioi u :=
    (tendsto_cdf_atTop μ) (isOpen_Ioi.mem_nhds hu)
  rcases (eventually_atTop.1 hEv) with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  have hcb : u < cdf μ b := hb b le_rfl
  exact hcb.le

lemma quantile_le_of_le_cdf (u y : ℝ) (hu : 0 < u) (huy : u ≤ cdf μ y) :
    quantile μ u ≤ y := by
  exact csInf_le (bddBelow_superlevel (μ := μ) u hu) huy

lemma le_cdf_of_quantile_le (u y : ℝ) (_hu0 : 0 < u) (hu1 : u < 1)
    (hy : quantile μ u ≤ y) : u ≤ cdf μ y := by
  by_contra hnot
  have hlt : cdf μ y < u := lt_of_not_ge hnot
  let eps : ℝ := (u - cdf μ y) / 2
  have heps : 0 < eps := by dsimp [eps]; linarith
  have hcont : ContinuousWithinAt (cdf μ) (Ici y) y := (cdf μ).right_continuous y
  rw [Metric.continuousWithinAt_iff] at hcont
  rcases hcont eps heps with ⟨δ, hδpos, hδ⟩
  let z : ℝ := y + δ / 2
  have hzy : y ≤ z := by dsimp [z]; linarith
  have hzdist : dist z y < δ := by
    rw [Real.dist_eq]
    have : |y + δ / 2 - y| = δ / 2 := by rw [add_sub_cancel_left, abs_of_nonneg]; linarith
    rw [this]
    linarith
  have hzcd : dist (cdf μ z) (cdf μ y) < eps := hδ hzy hzdist
  have hzlt : cdf μ z < u := by
    rw [Real.dist_eq] at hzcd
    have habs : |cdf μ z - cdf μ y| < (u - cdf μ y) / 2 := hzcd
    have : cdf μ z - cdf μ y < (u - cdf μ y) / 2 := lt_of_le_of_lt (le_abs_self _) habs
    linarith
  have hsubset : {t : ℝ | u ≤ cdf μ t} ⊆ Ioi z := by
    intro t ht
    by_contra hnotzt
    have htz : t ≤ z := le_of_not_gt hnotzt
    have hct : cdf μ t ≤ cdf μ z := (monotone_cdf μ) htz
    exact (not_le_of_gt hzlt) (le_trans ht hct)
  have hzne : ({t : ℝ | u ≤ cdf μ t} : Set ℝ).Nonempty :=
    nonempty_superlevel (μ := μ) u hu1
  have hle : z ≤ sInf {t : ℝ | u ≤ cdf μ t} :=
    le_csInf hzne (fun t ht => le_of_lt (hsubset ht))
  change z ≤ quantile μ u at hle
  have hzgt : y < z := by dsimp [z]; linarith
  linarith

lemma quantile_le_iff (u y : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    quantile μ u ≤ y ↔ u ≤ cdf μ y :=
  ⟨le_cdf_of_quantile_le u y hu0 hu1, quantile_le_of_le_cdf u y hu0⟩

lemma monotoneOn_quantile : MonotoneOn (quantile μ) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  exact csInf_le_csInf (bddBelow_superlevel (μ := μ) u hu.1)
    (nonempty_superlevel (μ := μ) v hv.2) (fun y hy => le_trans huv hy)

/-! ### A globally monotone representative -/

/-- `quantileTot lo hi hlo hhi` is a modification of `quantile μ` that is monotone on all of `ℝ`:
it equals `quantile μ u` for `u ∈ (0, 1)` (where the superlevel set `{y | u ≤ cdf μ y}` is
nonempty and bounded below), the constant `lo - 1` for `u ≤ 0`, and the constant `hi + 1` for
`u ≥ 1`, where `lo`, `hi` bound the quantile values on `(0, 1)`. -/
noncomputable def quantileTot (lo hi : ℝ)
    (_hlo : ∀ u ∈ Ioo (0 : ℝ) 1, lo ≤ quantile μ u)
    (_hhi : ∀ u ∈ Ioo (0 : ℝ) 1, quantile μ u ≤ hi) : ℝ → ℝ :=
  fun u => if u ≤ 0 then lo - 1 else if u < 1 then quantile μ u else hi + 1

section QuantileTotLemmas

variable {lo hi : ℝ}
  {hlo : ∀ u ∈ Ioo (0 : ℝ) 1, lo ≤ quantile μ u}
  {hhi : ∀ u ∈ Ioo (0 : ℝ) 1, quantile μ u ≤ hi}

lemma quantileTot_eq_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    quantileTot lo hi hlo hhi u = lo - 1 := by
  dsimp only [quantileTot]
  exact if_pos hu

lemma quantileTot_eq_of_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantileTot lo hi hlo hhi u = quantile μ u := by
  dsimp only [quantileTot]
  rw [if_neg (not_le.mpr hu.1), if_pos hu.2]

lemma quantileTot_eq_of_ge_one {u : ℝ} (hu : 1 ≤ u) :
    quantileTot lo hi hlo hhi u = hi + 1 := by
  dsimp only [quantileTot]
  rw [if_neg (by linarith : ¬ u ≤ 0), if_neg (by linarith : ¬ u < 1)]

/-- The representative stays in the interval `[lo - 1, hi + 1]` everywhere. -/
lemma quantileTot_bounds (hlohi : lo ≤ hi) (u : ℝ) :
    lo - 1 ≤ quantileTot lo hi hlo hhi u ∧ quantileTot lo hi hlo hhi u ≤ hi + 1 := by
  by_cases hu0 : u ≤ 0
  · rw [quantileTot_eq_of_nonpos hu0]
    exact ⟨le_rfl, by linarith⟩
  · by_cases hu1 : u < 1
    · rw [quantileTot_eq_of_Ioo ⟨by linarith, hu1⟩]
      exact ⟨by linarith [hlo u ⟨by linarith, hu1⟩],
        by linarith [hhi u ⟨by linarith, hu1⟩]⟩
    · rw [quantileTot_eq_of_ge_one (by linarith : 1 ≤ u)]
      exact ⟨by linarith, le_rfl⟩

/-- The representative is monotone on all of `ℝ`. -/
lemma quantileTot_monotone (hlohi : lo ≤ hi) : Monotone (quantileTot lo hi hlo hhi) := by
  intro u v huv
  by_cases hv0 : v ≤ 0
  · have hu0 : u ≤ 0 := le_trans huv hv0
    rw [quantileTot_eq_of_nonpos hu0, quantileTot_eq_of_nonpos hv0]
  · by_cases hv1 : v < 1
    · -- `v ∈ Ioo 0 1`
      have hvIoo : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hv1⟩
      by_cases hu0 : u ≤ 0
      · rw [quantileTot_eq_of_nonpos hu0, quantileTot_eq_of_Ioo hvIoo]
        linarith [hlo v hvIoo]
      · have hu1 : u < 1 := lt_of_le_of_lt huv hv1
        rw [quantileTot_eq_of_Ioo ⟨by linarith, hu1⟩, quantileTot_eq_of_Ioo hvIoo]
        exact monotoneOn_quantile ⟨by linarith, hu1⟩ hvIoo huv
    · -- `1 ≤ v`
      have hvge : 1 ≤ v := by linarith
      by_cases hu0 : u ≤ 0
      · rw [quantileTot_eq_of_nonpos hu0, quantileTot_eq_of_ge_one hvge]
        linarith
      · by_cases hu1 : u < 1
        · rw [quantileTot_eq_of_Ioo ⟨by linarith, hu1⟩, quantileTot_eq_of_ge_one hvge]
          linarith [hhi u ⟨by linarith, hu1⟩]
        · rw [quantileTot_eq_of_ge_one (by linarith : 1 ≤ u),
            quantileTot_eq_of_ge_one hvge]

/-- Hence the representative is measurable (monotone functions on `ℝ` are Borel measurable). -/
lemma quantileTot_measurable (hlohi : lo ≤ hi) : Measurable (quantileTot lo hi hlo hhi) :=
  (quantileTot_monotone hlohi).measurable

end QuantileTotLemmas

end TailRiskQ

/-!
# Infrastructure for the three-conjunct transfer (Theorem 1(i), items 1–3)

Shared elementary theory: closure of `Linf P` under shifts and positive scalings, algebra of
`distFn` / `essInfRV` / `tailDistFn` under those operations, and the mixture measure
`mixMeasure p e Q = p • dirac e + (1 - p) • Q` with its cdf computation.

Everything here is sorry-free and compiled against local mathlib rev 0df444a.
-/

namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory Set Filter Topology ENNReal
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (p : ℝ)

/-! ## Closure properties of `Linf P` -/

section LinfBasics

theorem mem_Linf_const (c : ℝ) : (fun _ : Ω => c) ∈ Linf P := by
  refine ⟨measurable_const, ⟨|c|, ?_⟩⟩
  filter_upwards with ω
  simp

theorem Linf_add {X Y : Ω → ℝ} (hX : X ∈ Linf P) (hY : Y ∈ Linf P) :
    (fun ω => X ω + Y ω) ∈ Linf P := by
  obtain ⟨hXm, C, hC⟩ := hX
  obtain ⟨hYm, D, hD⟩ := hY
  refine ⟨hXm.add hYm, ⟨C + D, ?_⟩⟩
  filter_upwards [hC, hD] with ω h1 h2
  calc |X ω + Y ω| ≤ |X ω| + |Y ω| := abs_add_le _ _
    _ ≤ C + D := by linarith

theorem Linf_sub_const {X : Ω → ℝ} (hX : X ∈ Linf P) (m : ℝ) :
    (fun ω => X ω - m) ∈ Linf P := by
  obtain ⟨hXm, C, hC⟩ := hX
  refine ⟨hXm.sub measurable_const, ⟨C + |m|, ?_⟩⟩
  filter_upwards [hC] with ω hω
  calc |X ω - m| = |X ω + -m| := by rw [sub_eq_add_neg]
    _ ≤ |X ω| + |-m| := abs_add_le _ _
    _ = |X ω| + |m| := by rw [abs_neg]
    _ ≤ C + |m| := by linarith

theorem Linf_const_mul {X : Ω → ℝ} (hX : X ∈ Linf P) (lam : ℝ) :
    (fun ω => lam * X ω) ∈ Linf P := by
  obtain ⟨hXm, C, hC⟩ := hX
  refine ⟨hXm.const_mul lam, ⟨|lam| * C, ?_⟩⟩
  filter_upwards [hC] with ω hω
  calc |lam * X ω| = |lam| * |X ω| := abs_mul _ _
    _ ≤ |lam| * C := mul_le_mul_of_nonneg_left hω (abs_nonneg _)

end LinfBasics

/-! ## Basic facts about `distFn` -/

section DistFn

theorem distFn_mono {X : Ω → ℝ} {x y : ℝ} (h : x ≤ y) : distFn P X x ≤ distFn P X y :=
  measureReal_mono (Set.ofPred_subset_ofPred.mpr (fun ω hω => le_trans hω h))

theorem distFn_nonneg (X : Ω → ℝ) (x : ℝ) : 0 ≤ distFn P X x := measureReal_nonneg

theorem distFn_le_one (X : Ω → ℝ) (x : ℝ) : distFn P X x ≤ 1 := measureReal_le_one

/-- If `|X| ≤ C` a.e. then `F_X` is already positive at `C`. -/
theorem distFn_pos_of_ae_abs_le {X : Ω → ℝ} (hXm : Measurable X) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) : 0 < distFn P X C := by
  set s : Set Ω := {ω | |X ω| ≤ C} with hs
  have hsm : MeasurableSet s := hXm.abs measurableSet_Iic
  have hnull : P sᶜ = 0 := by
    rw [show sᶜ = {ω | ¬ |X ω| ≤ C} from rfl, ← ae_iff]
    exact hC
  have hone : P s = 1 := by
    have h := measure_union (μ := P) (s₁ := s) (s₂ := sᶜ) disjoint_compl_right hsm.compl
    rw [Set.union_compl_self, hnull, add_zero] at h
    rw [← h, measure_univ]
  have hsub : s ⊆ {ω | X ω ≤ C} := by
    intro ω hω
    simp only [hs, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq]
    exact (abs_le.mp hω).2
  have hle : distFn P X C ≥ P.real s := measureReal_mono hsub
  have h1 : P.real s = 1 := by
    rw [measureReal_def, hone]
    norm_num
  rw [h1] at hle
  linarith

/-- If `X ≤ C` a.e. then `F_X (C) = 1`. -/
theorem distFn_eq_one_of_ae_le {X : Ω → ℝ} (hXm : Measurable X) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, X ω ≤ C) : distFn P X C = 1 := by
  have hae := ae_iff.mp hC
  have hnull : P.real {ω | C < X ω} = 0 := by
    refine measureReal_mono_null (s₂ := {ω | ¬ X ω ≤ C}) ?_ ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    · rw [measureReal_eq_zero_iff]
      exact hae
  have hset : {ω | X ω ≤ C}ᶜ = {ω | C < X ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hcomp : P.real {ω | X ω ≤ C}ᶜ = 0 := by rw [hset]; exact hnull
  have hsplit := probReal_add_probReal_compl (μ := P) (s := {ω | X ω ≤ C})
    (hXm measurableSet_Iic)
  show P.real {ω | X ω ≤ C} = 1
  linarith

/-- If `|X| ≤ C` a.e. then `F_X` vanishes strictly below `-C`. -/
theorem distFn_eq_zero_of_lt_neg {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {x : ℝ}
    (hx : x < -C) : distFn P X x = 0 := by
  unfold distFn
  refine measureReal_mono_null (s₁ := {ω | X ω ≤ x}) (s₂ := {ω | C < |X ω|}) ?_ ?_
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h2 : X ω < -C := lt_of_le_of_lt hω hx
    have h5 : -X ω ≤ |X ω| := neg_le_abs (X ω)
    linarith
  · have h : P {ω | ¬ |X ω| ≤ C} = 0 := ae_iff.mp hC
    rw [measureReal_eq_zero_iff]
    rwa [show {ω | C < |X ω|} = {ω | ¬ |X ω| ≤ C} from by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro hh <;> linarith]

/-- For an essentially bounded `X` the set `{x : 0 < F_X x}` is bounded below. -/
theorem bddBelow_distFn_pos {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) :
    BddBelow {x : ℝ | 0 < distFn P X x} := by
  refine ⟨-C, ?_⟩
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have hx' : 0 < distFn P X x := hx
  have hz := distFn_eq_zero_of_lt_neg hC hlt
  rw [hz] at hx'
  exact lt_irrefl 0 hx'

/-- Any point where the distribution function is positive lies to the right of `essInfRV`. -/
theorem essInfRV_le_of_pos {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {x : ℝ}
    (h : 0 < distFn P X x) : essInfRV P X ≤ x :=
  csInf_le (bddBelow_distFn_pos hC) h

/-- Below `essInfRV` the distribution function vanishes. -/
theorem distFn_eq_zero_of_lt_essInfRV {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {x : ℝ}
    (h : x < essInfRV P X) : distFn P X x = 0 := by
  by_contra hne
  have hpos : 0 < distFn P X x := lt_of_le_of_ne (distFn_nonneg X x) (Ne.symm hne)
  exact absurd (essInfRV_le_of_pos hC hpos) (not_le.mpr h)

/-- `essInfRV` is an almost-sure lower bound. -/
theorem ae_essInfRV_le {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) :
    ∀ᵐ ω ∂P, essInfRV P X ≤ X ω := by
  have key : ∀ x : ℝ, x < essInfRV P X → distFn P X x = 0 := fun x hx =>
    distFn_eq_zero_of_lt_essInfRV hC hx
  rw [ae_iff]
  have hsub : {ω | ¬ essInfRV P X ≤ X ω}
      ⊆ ⋃ n : ℕ, {ω | X ω ≤ essInfRV P X - 1 / ((n : ℝ) + 1)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
    have hε : 0 < essInfRV P X - X ω := by linarith
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ) hε
    exact Set.mem_iUnion.mpr ⟨N, by
      simp only [Set.mem_ofPred_eq]
      linarith⟩
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  intro n
  have hlt : essInfRV P X - 1 / ((n : ℝ) + 1) < essInfRV P X := by
    have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hz : distFn P X (essInfRV P X - 1 / ((n : ℝ) + 1)) = 0 := key _ hlt
  unfold distFn at hz
  rw [measureReal_eq_zero_iff] at hz
  exact hz

/-- If `c ≤ Y` a.e. then `F_Y` vanishes strictly below `c`. -/
theorem distFn_eq_zero_of_ae_ge {Y : Ω → ℝ} {c : ℝ} (h : ∀ᵐ ω ∂P, c ≤ Y ω) (x : ℝ) (hx : x < c) :
    distFn P Y x = 0 := by
  have hnull : P {ω | Y ω < c} = 0 :=
    measure_mono_null (t := {ω | ¬ c ≤ Y ω}) (by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith) (ae_iff.mp h)
  unfold distFn
  refine measureReal_mono_null (s₂ := {ω | Y ω < c}) ?_ ?_
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  · rw [measureReal_eq_zero_iff]
    exact hnull

/-- Under an a.e. order the distribution functions are reversed pointwise. -/
theorem distFn_anti_ae {X Y : Ω → ℝ} (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) (x : ℝ) :
    distFn P Y x ≤ distFn P X x := by
  have hnull : P.real {ω | Y ω ≤ x ∧ ¬ X ω ≤ x} = 0 := by
    refine measureReal_mono_null (s₂ := {ω | ¬ X ω ≤ Y ω}) ?_ ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith [hω.1, hω.2]
    · rw [measureReal_eq_zero_iff]
      exact ae_iff.mp hXY
  calc distFn P Y x
      = P.real {ω | Y ω ≤ x} := rfl
    _ ≤ P.real ({ω | X ω ≤ x} ∪ {ω | Y ω ≤ x ∧ ¬ X ω ≤ x}) :=
        measureReal_mono (by
          intro ω hω
          simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
          by_cases h : X ω ≤ x
          · exact Or.inl h
          · exact Or.inr ⟨hω, h⟩) (by finiteness)
    _ ≤ P.real {ω | X ω ≤ x} + P.real {ω | Y ω ≤ x ∧ ¬ X ω ≤ x} := measureReal_union_le _ _
    _ = P.real {ω | X ω ≤ x} := by rw [hnull]; simp

/-- Shift identity for distribution functions. -/
theorem distFn_sub_const (X : Ω → ℝ) (m x : ℝ) :
    distFn P (fun ω => X ω - m) x = distFn P X (x + m) := by
  unfold distFn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Positive-scaling identity for distribution functions. -/
theorem distFn_const_mul {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    distFn P (fun ω => lam * X ω) x = distFn P X (x / lam) := by
  unfold distFn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [le_div_iff₀ hlam, mul_comm]

end DistFn

/-! ## `tailDistFn` algebra -/

section TailDist

theorem tailDistFn_sub_const (X : Ω → ℝ) (m x : ℝ) :
    tailDistFn P p (fun ω => X ω - m) x = tailDistFn P p X (x + m) := by
  unfold tailDistFn
  rw [distFn_sub_const]

theorem tailDistFn_const_mul {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    tailDistFn P p (fun ω => lam * X ω) x = tailDistFn P p X (x / lam) := by
  unfold tailDistFn
  rw [distFn_const_mul hlam]

theorem tailDistFn_bounds (hp0 : 0 < p) (hp1 : p < 1) (X : Ω → ℝ) (x : ℝ) :
    0 ≤ tailDistFn P p X x ∧ tailDistFn P p X x ≤ 1 := by
  have hF0 : 0 ≤ distFn P X x := distFn_nonneg X x
  have hF1 : distFn P X x ≤ 1 := distFn_le_one X x
  constructor
  · unfold tailDistFn
    exact div_nonneg (le_max_right _ _) (by linarith)
  · unfold tailDistFn
    have hnum : max (distFn P X x - p) 0 ≤ 1 - p := by
      apply max_le
      · linarith
      · linarith
    exact (div_le_one (by linarith : (0:ℝ) < 1 - p)).mpr hnum

end TailDist

/-! ## `essInfRV` machinery -/

section EssInfRV

/-- Just above `essInfRV` the distribution function is positive. -/
theorem zero_lt_distFn_add_essInfRV {X : Ω → ℝ} (hXm : Measurable X) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    0 < distFn P X (essInfRV P X + ε) := by
  by_contra hnot
  have hz : distFn P X (essInfRV P X + ε) = 0 :=
    le_antisymm (le_of_not_gt hnot) (distFn_nonneg X _)
  have hsub : {x : ℝ | 0 < distFn P X x} ⊆ Set.Ioi (essInfRV P X + ε) := by
    intro x hx
    have hx0 : 0 < distFn P X x := hx
    by_contra hxb
    have hle : distFn P X x ≤ distFn P X (essInfRV P X + ε) :=
      distFn_mono (le_of_not_gt hxb)
    have : distFn P X x ≤ 0 := by linarith
    linarith
  have hbdd : BddBelow {x : ℝ | 0 < distFn P X x} := bddBelow_distFn_pos hC
  have hne : ({x : ℝ | 0 < distFn P X x} : Set ℝ).Nonempty :=
    ⟨C, distFn_pos_of_ae_abs_le hXm hC⟩
  have hge : essInfRV P X + ε ≤ essInfRV P X :=
    le_csInf hne (fun x hx => le_of_lt (hsub hx))
  linarith

/-- An almost-sure lower bound together with positivity of the cdf arbitrarily close above it
characterises `essInfRV`. -/
theorem essInfRV_unique {Y : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |Y ω| ≤ C) {c : ℝ}
    (h1 : ∀ᵐ ω ∂P, c ≤ Y ω) (h2 : ∀ ε : ℝ, 0 < ε → 0 < distFn P Y (c + ε)) :
    c = essInfRV P Y := by
  have hSne : ({x : ℝ | 0 < distFn P Y x} : Set ℝ).Nonempty := ⟨c + 1, h2 1 zero_lt_one⟩
  have hlower : c ≤ essInfRV P Y := by
    refine le_csInf hSne ?_
    intro s hs
    have hs0 : 0 < distFn P Y s := hs
    by_contra hsc
    have hs' : s < c := lt_of_not_ge hsc
    have hz := distFn_eq_zero_of_ae_ge h1 s hs'
    rw [hz] at hs0
    exact lt_irrefl 0 hs0
  have hupper : essInfRV P Y ≤ c := by
    by_contra hcon
    have hc : c < essInfRV P Y := lt_of_not_ge hcon
    have hε : 0 < (essInfRV P Y - c) / 2 := by linarith
    have hle : essInfRV P Y ≤ c + (essInfRV P Y - c) / 2 :=
      csInf_le (bddBelow_distFn_pos hC) (h2 _ hε)
    linarith
  exact le_antisymm hlower hupper

/-- Monotonicity of `essInfRV` along the a.e. order. -/
theorem essInfRV_anti_ae {X Y : Ω → ℝ} (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) (hX : X ∈ Linf P)
    (hY : Y ∈ Linf P) : essInfRV P X ≤ essInfRV P Y := by
  obtain ⟨hXm, CX, hXC⟩ := hX
  obtain ⟨hYm, CY, hYC⟩ := hY
  have hsub : {x : ℝ | 0 < distFn P Y x} ⊆ {x : ℝ | 0 < distFn P X x} := by
    intro x hx
    exact lt_of_lt_of_le hx (distFn_anti_ae hXY x)
  exact csInf_le_csInf (bddBelow_distFn_pos hXC) ⟨CY, distFn_pos_of_ae_abs_le hYm hYC⟩ hsub

/-- `essInfRV` commutes with translation. -/
theorem essInfRV_sub_const {X : Ω → ℝ} (hX : X ∈ Linf P) (m : ℝ) :
    essInfRV P (fun ω => X ω - m) = essInfRV P X - m := by
  obtain ⟨hXm, C, hXC⟩ := hX
  refine (essInfRV_unique (P := P) (C := C + |m|) (Y := fun ω => X ω - m) (c := essInfRV P X - m) ?_ ?_ ?_).symm
  · filter_upwards [hXC] with ω hω
    calc |X ω - m| = |X ω + -m| := by rw [sub_eq_add_neg]
      _ ≤ |X ω| + |-m| := abs_add_le _ _
      _ = |X ω| + |m| := by rw [abs_neg]
      _ ≤ C + |m| := by linarith
  · filter_upwards [ae_essInfRV_le hXC] with ω hω
    linarith
  · intro ε hε
    rw [distFn_sub_const]
    have harg : essInfRV P X - m + ε + m = essInfRV P X + ε := by ring
    rw [harg]
    exact zero_lt_distFn_add_essInfRV hXm hXC hε

/-- `essInfRV` commutes with positive scaling. -/
theorem essInfRV_const_mul {X : Ω → ℝ} (hX : X ∈ Linf P) {lam : ℝ} (hlam : 0 < lam) :
    essInfRV P (fun ω => lam * X ω) = lam * essInfRV P X := by
  obtain ⟨hXm, C, hXC⟩ := hX
  refine (essInfRV_unique (P := P) (C := lam * C) (Y := fun ω => lam * X ω) (c := lam * essInfRV P X) ?_ ?_ ?_).symm
  · filter_upwards [hXC] with ω hω
    calc |lam * X ω| = |lam| * |X ω| := abs_mul _ _
      _ = lam * |X ω| := by rw [abs_of_pos hlam]
      _ ≤ lam * C := mul_le_mul_of_nonneg_left hω hlam.le
  · filter_upwards [ae_essInfRV_le hXC] with ω hω
    exact mul_le_mul_of_nonneg_left hω hlam.le
  · intro ε hε
    rw [distFn_const_mul hlam]
    have harg : (lam * essInfRV P X + ε) / lam = essInfRV P X + ε / lam := by
      field_simp
    rw [harg]
    exact zero_lt_distFn_add_essInfRV hXm hXC (div_pos hε hlam)

end EssInfRV

/-! ## The mixture measure and its cdf -/

section MixMeasure

/-- The mixture measure `p • dirac e + (1 - p) • Q`, real weights written via `ENNReal.ofReal`. -/
noncomputable def mixMeasure (p : ℝ) (e : ℝ) (Q : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac e + ENNReal.ofReal (1 - p) • Q

private lemma dirac_univ_real (e : ℝ) : (Measure.dirac e).real (Set.univ : Set ℝ) = 1 := by
  rw [measureReal_def, Measure.dirac_apply' e MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ e)]
  simp

private lemma dirac_Iic_real (e x : ℝ) :
    (Measure.dirac e).real (Set.Iic x) = if e ≤ x then 1 else 0 := by
  by_cases h : e ≤ x
  · have hmem : e ∈ Set.Iic x := h
    rw [if_pos h, measureReal_def, Measure.dirac_apply' e measurableSet_Iic,
      Set.indicator_of_mem hmem]
    simp
  · have hnot : e ∉ Set.Iic x := h
    rw [if_neg h, measureReal_def, Measure.dirac_apply' e measurableSet_Iic,
      Set.indicator_of_notMem hnot]
    simp

theorem mixMeasure_isProb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (e : ℝ) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (mixMeasure p e Q) := by
  rw [isProbabilityMeasure_iff_real]
  have hfin1 : (ENNReal.ofReal p • Measure.dirac e) (Set.univ : Set ℝ) ≠ ∞ := by
    have hd : Measure.dirac e (Set.univ : Set ℝ) = 1 := by
      rw [Measure.dirac_apply' e MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ e)]
      rfl
    have hsm : ENNReal.ofReal p • (1 : ℝ≥0∞) = ENNReal.ofReal p := by simp
    rw [Measure.smul_apply, hd, hsm]
    exact ENNReal.ofReal_ne_top
  have hfin2 : (ENNReal.ofReal (1 - p) • Q) (Set.univ : Set ℝ) ≠ ∞ := by
    have hsm : ENNReal.ofReal (1 - p) • (1 : ℝ≥0∞) = ENNReal.ofReal (1 - p) := by simp
    rw [Measure.smul_apply, measure_univ, hsm]
    exact ENNReal.ofReal_ne_top
  calc (mixMeasure p e Q).real Set.univ
      = ((ENNReal.ofReal p • Measure.dirac e) Set.univ +
          (ENNReal.ofReal (1 - p) • Q) Set.univ).toReal := by
        rw [mixMeasure, measureReal_def, Measure.add_apply]
    _ = ((ENNReal.ofReal p • Measure.dirac e) Set.univ).toReal +
        ((ENNReal.ofReal (1 - p) • Q) Set.univ).toReal :=
        ENNReal.toReal_add hfin1 hfin2
    _ = (ENNReal.ofReal p • Measure.dirac e).real Set.univ +
        (ENNReal.ofReal (1 - p) • Q).real Set.univ := by
        simp only [measureReal_def]
    _ = (ENNReal.ofReal p).toReal * (Measure.dirac e).real Set.univ +
        (ENNReal.ofReal (1 - p)).toReal * Q.real Set.univ := by
        rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
    _ = p * 1 + (1 - p) * 1 := by
        rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
          dirac_univ_real, probReal_univ]
    _ = 1 := by ring

theorem cdf_mixMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (e : ℝ) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (x : ℝ) :
    cdf (mixMeasure p e Q) x =
      p * (if e ≤ x then 1 else 0) + (1 - p) * Q.real (Set.Iic x) := by
  haveI : IsProbabilityMeasure (mixMeasure p e Q) := mixMeasure_isProb hp0 hp1 e Q
  rw [ProbabilityTheory.cdf_eq_real]
  have hfin1 : (ENNReal.ofReal p • Measure.dirac e) (Set.Iic x) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_)
    have hd : Measure.dirac e (Set.univ : Set ℝ) = 1 := by
      rw [Measure.dirac_apply' e MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ e)]
      rfl
    have hsm : ENNReal.ofReal p • (1 : ℝ≥0∞) = ENNReal.ofReal p := by simp
    rw [Measure.smul_apply, hd, hsm]
    exact ENNReal.ofReal_lt_top
  have hfin2 : (ENNReal.ofReal (1 - p) • Q) (Set.Iic x) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_)
    have hsm : ENNReal.ofReal (1 - p) • (1 : ℝ≥0∞) = ENNReal.ofReal (1 - p) := by simp
    rw [Measure.smul_apply, measure_univ, hsm]
    exact ENNReal.ofReal_lt_top
  calc (mixMeasure p e Q).real (Set.Iic x)
      = ((ENNReal.ofReal p • Measure.dirac e) (Set.Iic x) +
          (ENNReal.ofReal (1 - p) • Q) (Set.Iic x)).toReal := by
        rw [mixMeasure, measureReal_def, Measure.add_apply]
    _ = (ENNReal.ofReal p • Measure.dirac e).real (Set.Iic x) +
        (ENNReal.ofReal (1 - p) • Q).real (Set.Iic x) :=
        ENNReal.toReal_add hfin1 hfin2
    _ = (ENNReal.ofReal p).toReal * (Measure.dirac e).real (Set.Iic x) +
        (ENNReal.ofReal (1 - p)).toReal * Q.real (Set.Iic x) := by
        rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
    _ = p * (if e ≤ x then 1 else 0) + (1 - p) * Q.real (Set.Iic x) := by
        rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
          dirac_Iic_real]

end MixMeasure

end TailRiskTheory.Generator

/-!
# Realization machinery for the three-conjunct transfer

Given a uniform random variable `U` with `P.map U = volume.restrict (Icc 0 1)`, we build

* `mixRep p hp0 hp1 U W hWm C hWC` — a realization `M` of the mixture law
  `p • dirac (essInfRV P W) + (1 - p) • (P.map W)`, so `IsPMixOf P p W M` holds;
* `tailRep p U W hWm C hWC` — a realization `Z` of the tail law with
  `distFn P Z x = tailDistFn P p W x`, i.e. `IsPTailOf P p W Z`.

Both are built from the globally monotone representative `TailRiskQ.quantileTot`, so they are
genuinely measurable elements of `Linf P`. All computations route through
`map_measureReal_apply` and the quantile–cdf Galois adjunction `quantile_le_iff`; no measure
extensionality is used.
-/

namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory Set Filter Topology ENNReal
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)
open TailRiskQ (quantile quantileTot quantile_le_iff quantile_le_of_le_cdf le_cdf_of_quantile_le
  quantileTot_eq_of_Ioo quantileTot_eq_of_nonpos quantileTot_eq_of_ge_one quantileTot_monotone
  quantileTot_measurable quantileTot_bounds monotoneOn_quantile)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (p : ℝ)

/-! ## Volume computations on `[0, 1]` -/

section VolumeBasics

lemma volume_real_Iic_inter_Icc_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume.real (Set.Iic t ∩ Set.Icc (0 : ℝ) 1) = t := by
  have hset : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) t := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, le_trans h2 ht1⟩
  rw [hset, Real.volume_real_Icc, sub_zero, max_eq_left ht0]

lemma volume_real_Iic_inter_Icc_of_neg {t : ℝ} (ht : t < 0) :
    volume.real (Set.Iic t ∩ Set.Icc (0 : ℝ) 1) = 0 := by
  have hset : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨h1, h2, _⟩
      linarith
    · intro h
      exact False.elim h
  rw [hset]
  exact measureReal_empty

/-- The preimage under `U` of the complement of `(0, 1)` is `P`-null, because
`P.map U = volume.restrict (Icc 0 1)` puts no mass outside `[0, 1]` and none on `{0, 1}`. -/
lemma preimage_Ioo_compl_null {U : Ω → ℝ} (hUm : Measurable U)
    (hUmap : P.map U = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    P (U ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := by
  rw [← Measure.map_apply hUm measurableSet_Ioo.compl, hUmap,
    Measure.restrict_apply measurableSet_Ioo.compl]
  have hset : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = ({0, 1} : Set ℝ) := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Icc] at h1 h2
      by_cases hlt : ω < 1
      · have h0 : ¬ 0 < ω := fun ho => h1 ⟨ho, hlt⟩
        exact Or.inl (le_antisymm (not_lt.mp h0) h2.1)
      · exact Or.inr (le_antisymm h2.2 (not_lt.mp hlt))
    · rintro (rfl | rfl)
      · refine ⟨?_, ⟨by norm_num, by norm_num⟩⟩
        intro hIn
        simp only [Set.mem_Ioo] at hIn
        linarith
      · refine ⟨?_, ⟨by norm_num, by norm_num⟩⟩
        intro hIn
        simp only [Set.mem_Ioo] at hIn
        linarith
  have hfinal : volume (({0, 1} : Set ℝ)) = 0 := by
    have hunion : ({0, 1} : Set ℝ) = ({0} : Set ℝ) ∪ ({1} : Set ℝ) := by
      ext ω
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    rw [hunion]
    refine le_antisymm ?_ zero_le
    calc volume (({0} : Set ℝ) ∪ ({1} : Set ℝ))
        ≤ volume ({0} : Set ℝ) + volume ({1} : Set ℝ) := measure_union_le _ _
      _ = 0 + 0 := by rw [Real.volume_singleton, Real.volume_singleton]
      _ ≤ 0 := by simp
  rw [hset, hfinal]

lemma null_notIo {U : Ω → ℝ} (hUm : Measurable U)
    (hUmap : P.map U = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  show P (U ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0
  exact preimage_Ioo_compl_null hUm hUmap

lemma level_mem_Ioo (hp0 : 0 < p) (hp1 : p < 1) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    p + (1 - p) * u ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · have h1 : 0 < (1 - p) * u := mul_pos (sub_pos.mpr hp1) hu.1
    linarith
  · have h1 : (1 - p) * u < (1 - p) * 1 := mul_lt_mul_of_pos_left hu.2 (sub_pos.mpr hp1)
    have h2 : (1 - p) * (1 : ℝ) = 1 - p := by ring
    linarith

lemma preimage_Iic_congr (f : Ω → ℝ) (t : ℝ) :
    {ω | f ω ≤ t} = f ⁻¹' Set.Iic t := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]

end VolumeBasics

/-! ## Bridge between `distFn`, pushforwards and `cdf` -/

section CdfBridge

lemma measure_map_Iic {W : Ω → ℝ} (hWm : Measurable W) (y : ℝ) :
    (P.map W).real (Set.Iic y) = P.real {ω | W ω ≤ y} := by
  have h : W ⁻¹' Set.Iic y = {ω | W ω ≤ y} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
  rw [measureReal_def,
    show (P.map W) (Set.Iic y) = P {ω | W ω ≤ y} from by
      rw [Measure.map_apply hWm measurableSet_Iic, h],
    measureReal_def]

lemma measure_map_Iic_distFn {W : Ω → ℝ} (hWm : Measurable W) (y : ℝ) :
    (P.map W).real (Set.Iic y) = distFn P W y := by
  rw [measure_map_Iic hWm]
  rfl

lemma cdf_map_distFn {W : Ω → ℝ} (hWm : Measurable W) (x : ℝ) :
    cdf (P.map W) x = distFn P W x := by
  haveI : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hWm.aemeasurable
  rw [ProbabilityTheory.cdf_eq_real, measure_map_Iic hWm]
  rfl

end CdfBridge

/-! ## Quantile order and bounds -/

section QuantileOrder

/-- Larger cdf ⇒ smaller quantile (pointwise, on `(0, 1)`). -/
lemma quantile_anti_cdf {μ ν : Measure ℝ} (h : ∀ y, cdf ν y ≤ cdf μ y) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) : quantile μ u ≤ quantile ν u := by
  rw [TailRiskQ.quantile_le_iff u (quantile ν u) hu0 hu1]
  exact le_trans (TailRiskQ.le_cdf_of_quantile_le u (quantile ν u) hu0 hu1 (le_rfl)) (h _)

/-- If the cdf of `μ` vanishes below `e` and equals `1` at `C` (with `e ≤ C`), then the
quantile of `μ` on `(0, 1)` stays in `[e, C]`. -/
lemma quantile_bounds {μ : Measure ℝ} {e C : ℝ} (heC : e ≤ C)
    (hzero : ∀ y, y < e → cdf μ y = 0) (hone : cdf μ C = 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    e ≤ quantile μ u ∧ quantile μ u ≤ C := by
  have hbdd : BddBelow {y : ℝ | u ≤ cdf μ y} := by
    refine ⟨e, ?_⟩
    intro y hy
    have hy' : u ≤ cdf μ y := hy
    by_contra hlt
    have hlt' : y < e := not_le.mp hlt
    have hz : cdf μ y = 0 := hzero y hlt'
    rw [hz] at hy'
    linarith
  have hne : ({y : ℝ | u ≤ cdf μ y} : Set ℝ).Nonempty :=
    ⟨C, show u ≤ cdf μ C from by rw [hone]; linarith⟩
  constructor
  · exact le_csInf hne (fun y hy => by
      have hy' : u ≤ cdf μ y := hy
      by_contra hlt
      have hlt' : y < e := not_le.mp hlt
      have hz := hzero y hlt'
      rw [hz] at hy'
      linarith)
  · exact csInf_le hbdd (show u ≤ cdf μ C from by rw [hone]; linarith)

end QuantileOrder

/-! ## Essential-bound facts for `essInfRV` -/

section EssInfBounds

lemma essInfRV_le_bound {W : Ω → ℝ} (hWm : Measurable W) (C : ℝ)
    (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) : essInfRV P W ≤ C := by
  by_contra h
  have hpos := distFn_pos_of_ae_abs_le hWm hWC
  have hz := distFn_eq_zero_of_lt_essInfRV hWC (by linarith : C < essInfRV P W)
  linarith

lemma neg_C_le_essInfRV {W : Ω → ℝ} (hWm : Measurable W) (C : ℝ)
    (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) : -C ≤ essInfRV P W := by
  refine le_csInf ?_ ?_
  · exact ⟨C, distFn_pos_of_ae_abs_le hWm hWC⟩
  · intro x hx
    by_contra hlt
    have hz : distFn P W x = 0 :=
      distFn_eq_zero_of_ae_ge (by filter_upwards [hWC] with ω hω; exact (abs_le.mp hω).1) x
        (not_le.mp hlt)
    have hx' : 0 < distFn P W x := hx
    rw [hz] at hx'
    exact lt_irrefl 0 hx'

end EssInfBounds

/-! ## cdf values of the mixture and pushforward measures -/

section MixtureCdf

lemma cdf_mixMeasure_zero_below (hp0 : 0 < p) (hp1 : p < 1) {W : Ω → ℝ}
    (hWm : Measurable W) (C : ℝ) (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) {y : ℝ} (hy : y < essInfRV P W) :
    cdf (mixMeasure p (essInfRV P W) (P.map W)) y = 0 := by
  haveI : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hWm.aemeasurable
  rw [cdf_mixMeasure hp0 hp1 (essInfRV P W) (P.map W) y]
  have h1 : (if essInfRV P W ≤ y then (1 : ℝ) else 0) = 0 :=
    if_neg (by linarith : ¬ essInfRV P W ≤ y)
  have h2 : (P.map W).real (Set.Iic y) = 0 := by
    rw [measure_map_Iic_distFn hWm]
    exact distFn_eq_zero_of_ae_ge (ae_essInfRV_le hWC) y hy
  rw [h1, h2]
  ring

lemma cdf_mixMeasure_at_top (hp0 : 0 < p) (hp1 : p < 1) {W : Ω → ℝ}
    (hWm : Measurable W) (C : ℝ) (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) (heC : essInfRV P W ≤ C) :
    cdf (mixMeasure p (essInfRV P W) (P.map W)) C = 1 := by
  haveI : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hWm.aemeasurable
  rw [cdf_mixMeasure hp0 hp1 (essInfRV P W) (P.map W) C]
  have h1 : (if essInfRV P W ≤ C then (1 : ℝ) else 0) = 1 := if_pos heC
  have hbound : ∀ᵐ ω ∂P, W ω ≤ C := by
    filter_upwards [hWC] with ω hω
    exact (abs_le.mp hω).2
  have h2 : (P.map W).real (Set.Iic C) = 1 := by
    rw [measure_map_Iic_distFn hWm]
    exact distFn_eq_one_of_ae_le hWm hbound
  rw [h1, h2]
  ring

lemma cdf_map_zero_below {W : Ω → ℝ} (hWm : Measurable W) (C : ℝ)
    (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) {y : ℝ} (hy : y < essInfRV P W) :
    cdf (P.map W) y = 0 := by
  rw [cdf_map_distFn hWm]
  exact distFn_eq_zero_of_ae_ge (ae_essInfRV_le hWC) y hy

lemma cdf_map_at_top {W : Ω → ℝ} (hWm : Measurable W) (C : ℝ)
    (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) : cdf (P.map W) C = 1 := by
  have hbound : ∀ᵐ ω ∂P, W ω ≤ C := by
    filter_upwards [hWC] with ω hω
    exact (abs_le.mp hω).2
  rw [cdf_map_distFn hWm]
  exact distFn_eq_one_of_ae_le hWm hbound

end MixtureCdf

/-! ## Quantile bounds on `(0, 1)` for the two realized laws -/

section RepBounds

lemma mixRep_hlo (hp0 : 0 < p) (hp1 : p < 1) {W : Ω → ℝ} (hWm : Measurable W) (C : ℝ)
    (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      essInfRV P W ≤ quantile (mixMeasure p (essInfRV P W) (P.map W)) u := by
  have heC := essInfRV_le_bound hWm C hWC
  intro u hu
  exact (quantile_bounds heC (fun y hy => cdf_mixMeasure_zero_below p hp0 hp1 hWm C hWC hy)
    (cdf_mixMeasure_at_top p hp0 hp1 hWm C hWC heC) hu.1 hu.2).1

lemma mixRep_hhi (hp0 : 0 < p) (hp1 : p < 1) {W : Ω → ℝ} (hWm : Measurable W) (C : ℝ)
    (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      quantile (mixMeasure p (essInfRV P W) (P.map W)) u ≤ C := by
  have heC := essInfRV_le_bound hWm C hWC
  intro u hu
  exact (quantile_bounds heC (fun y hy => cdf_mixMeasure_zero_below p hp0 hp1 hWm C hWC hy)
    (cdf_mixMeasure_at_top p hp0 hp1 hWm C hWC heC) hu.1 hu.2).2

lemma tailRep_hlo {W : Ω → ℝ} (hWm : Measurable W) (C : ℝ)
    (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, essInfRV P W ≤ quantile (P.map W) u := by
  have heC := essInfRV_le_bound hWm C hWC
  intro u hu
  exact (quantile_bounds heC (fun y hy => cdf_map_zero_below hWm C hWC hy)
    (cdf_map_at_top hWm C hWC) hu.1 hu.2).1

lemma tailRep_hhi {W : Ω → ℝ} (hWm : Measurable W) (C : ℝ)
    (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, quantile (P.map W) u ≤ C := by
  have heC := essInfRV_le_bound hWm C hWC
  intro u hu
  exact (quantile_bounds heC (fun y hy => cdf_map_zero_below hWm C hWC hy)
    (cdf_map_at_top hWm C hWC) hu.1 hu.2).2

end RepBounds

/-! ## The two realizations -/

section Reps

/-- Mixture realization of `W`: `quantileTot` of the mixture law `mixMeasure p (essInfRV P W) (P.map W)`
evaluated at `U`. -/
noncomputable def mixRep (hp0 : 0 < p) (hp1 : p < 1) (U : Ω → ℝ) (W : Ω → ℝ)
    (hWm : Measurable W) (C : ℝ) (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) : Ω → ℝ :=
  fun ω => quantileTot (essInfRV P W) C (mixRep_hlo p hp0 hp1 hWm C hWC)
    (mixRep_hhi p hp0 hp1 hWm C hWC) (U ω)

/-- Tail realization of `W`: `quantileTot` of the law `P.map W` evaluated at the shifted level
`p + (1 - p) * U`. -/
noncomputable def tailRep (U : Ω → ℝ) (W : Ω → ℝ) (hWm : Measurable W) (C : ℝ)
    (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) : Ω → ℝ :=
  fun ω => quantileTot (essInfRV P W) C (tailRep_hlo hWm C hWC) (tailRep_hhi hWm C hWC)
    (p + (1 - p) * U ω)

lemma mixRep_mem_Linf (hp0 : 0 < p) (hp1 : p < 1) (U : Ω → ℝ) (hUm : Measurable U)
    (W : Ω → ℝ) (hWm : Measurable W) (C : ℝ) (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) :
    mixRep p hp0 hp1 U W hWm C hWC ∈ Linf P := by
  refine ⟨?_, ⟨|C| + 1, ?_⟩⟩
  · have hgm : Measurable (quantileTot (essInfRV P W) C
        (mixRep_hlo p hp0 hp1 hWm C hWC) (mixRep_hhi p hp0 hp1 hWm C hWC)) :=
      quantileTot_measurable (essInfRV_le_bound hWm C hWC)
    have heq : mixRep p hp0 hp1 U W hWm C hWC =
        (quantileTot (essInfRV P W) C (mixRep_hlo p hp0 hp1 hWm C hWC)
          (mixRep_hhi p hp0 hp1 hWm C hWC)) ∘ U := rfl
    rw [heq]
    exact hgm.comp hUm
  · filter_upwards with ω
    have hb1 : essInfRV P W - 1 ≤ mixRep p hp0 hp1 U W hWm C hWC ω :=
      (quantileTot_bounds (essInfRV_le_bound hWm C hWC) (U ω)).1
    have hb2 : mixRep p hp0 hp1 U W hWm C hWC ω ≤ C + 1 :=
      (quantileTot_bounds (essInfRV_le_bound hWm C hWC) (U ω)).2
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_C_le_essInfRV hWm C hWC, le_abs_self C]
    · linarith [le_abs_self C]

lemma tailRep_mem_Linf (U : Ω → ℝ) (hUm : Measurable U) (W : Ω → ℝ) (hWm : Measurable W)
    (C : ℝ) (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) :
    tailRep p U W hWm C hWC ∈ Linf P := by
  have hlev : Measurable (fun ω => p + (1 - p) * U ω) :=
    measurable_const.add (measurable_const.mul hUm)
  refine ⟨?_, ⟨|C| + 1, ?_⟩⟩
  · have hgm : Measurable (quantileTot (essInfRV P W) C
        (tailRep_hlo hWm C hWC) (tailRep_hhi hWm C hWC)) :=
      quantileTot_measurable (essInfRV_le_bound hWm C hWC)
    have heq : tailRep p U W hWm C hWC =
        (quantileTot (essInfRV P W) C (tailRep_hlo hWm C hWC)
          (tailRep_hhi hWm C hWC)) ∘ (fun ω => p + (1 - p) * U ω) := rfl
    rw [heq]
    exact hgm.comp hlev
  · filter_upwards with ω
    have hb1 : essInfRV P W - 1 ≤ tailRep p U W hWm C hWC ω :=
      (quantileTot_bounds (essInfRV_le_bound hWm C hWC) (p + (1 - p) * U ω)).1
    have hb2 : tailRep p U W hWm C hWC ω ≤ C + 1 :=
      (quantileTot_bounds (essInfRV_le_bound hWm C hWC) (p + (1 - p) * U ω)).2
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_C_le_essInfRV hWm C hWC, le_abs_self C]
    · linarith [le_abs_self C]

end Reps

/-! ## Distribution functions of the realizations -/

section MainComputations

/-- The mixture realization has the mixture cdf as its distribution function. -/
theorem distFn_mixRep (hp0 : 0 < p) (hp1 : p < 1) {U : Ω → ℝ} (hUm : Measurable U)
    (hUmap : P.map U = volume.restrict (Set.Icc (0 : ℝ) 1))
    (W : Ω → ℝ) (hWm : Measurable W) (C : ℝ) (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) (x : ℝ) :
    distFn P (mixRep p hp0 hp1 U W hWm C hWC) x =
      cdf (mixMeasure p (essInfRV P W) (P.map W)) x := by
  calc distFn P (mixRep p hp0 hp1 U W hWm C hWC) x
      = P.real {ω | mixRep p hp0 hp1 U W hWm C hWC ω ≤ x} := rfl
    _ = P.real {ω | U ω ≤ cdf (mixMeasure p (essInfRV P W) (P.map W)) x} := by
        have hEv : {ω | mixRep p hp0 hp1 U W hWm C hWC ω ≤ x} =ᵐ[P]
            {ω | U ω ≤ cdf (mixMeasure p (essInfRV P W) (P.map W)) x} := by
          filter_upwards [null_notIo hUm hUmap] with ω hω
          have hiff : (mixRep p hp0 hp1 U W hWm C hWC ω ≤ x) ↔
              (U ω ≤ cdf (mixMeasure p (essInfRV P W) (P.map W)) x) := by
            dsimp only [mixRep]
            rw [quantileTot_eq_of_Ioo hω, TailRiskQ.quantile_le_iff (U ω) x hω.1 hω.2]
          exact propext hiff
        exact measureReal_congr hEv
    _ = (P.map U).real (Set.Iic (cdf (mixMeasure p (essInfRV P W) (P.map W)) x)) := by
        rw [preimage_Iic_congr, ← map_measureReal_apply hUm measurableSet_Iic]
    _ = (volume.restrict (Set.Icc (0 : ℝ) 1)).real
        (Set.Iic (cdf (mixMeasure p (essInfRV P W) (P.map W)) x)) := by rw [hUmap]
    _ = volume.real (Set.Iic (cdf (mixMeasure p (essInfRV P W) (P.map W)) x) ∩
        Set.Icc (0 : ℝ) 1) := measureReal_restrict_apply measurableSet_Iic
    _ = cdf (mixMeasure p (essInfRV P W) (P.map W)) x :=
        volume_real_Iic_inter_Icc_of_mem
          (cdf_nonneg (mixMeasure p (essInfRV P W) (P.map W)) x)
          (cdf_le_one (mixMeasure p (essInfRV P W) (P.map W)) x)

/-- The tail realization realizes `tailDistFn P p W`. -/
theorem distFn_tailRep (hp0 : 0 < p) (hp1 : p < 1) {U : Ω → ℝ} (hUm : Measurable U)
    (hUmap : P.map U = volume.restrict (Set.Icc (0 : ℝ) 1))
    (W : Ω → ℝ) (hWm : Measurable W) (C : ℝ) (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) (x : ℝ) :
    distFn P (tailRep p U W hWm C hWC) x = tailDistFn P p W x := by
  calc distFn P (tailRep p U W hWm C hWC) x
      = P.real {ω | tailRep p U W hWm C hWC ω ≤ x} := rfl
    _ = P.real {ω | U ω ≤ (cdf (P.map W) x - p) / (1 - p)} := by
        have hEv : {ω | tailRep p U W hWm C hWC ω ≤ x} =ᵐ[P]
            {ω | U ω ≤ (cdf (P.map W) x - p) / (1 - p)} := by
          filter_upwards [null_notIo hUm hUmap] with ω hω
          have hiff : (tailRep p U W hWm C hWC ω ≤ x) ↔
              (U ω ≤ (cdf (P.map W) x - p) / (1 - p)) := by
            dsimp only [tailRep]
            have hlio : p + (1 - p) * U ω ∈ Set.Ioo (0 : ℝ) 1 := level_mem_Ioo p hp0 hp1 hω
            rw [quantileTot_eq_of_Ioo hlio,
              TailRiskQ.quantile_le_iff (p + (1 - p) * U ω) x hlio.1 hlio.2]
            rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - p)]
            constructor <;> intro h <;> linarith
          exact propext hiff
        exact measureReal_congr hEv
    _ = (P.map U).real (Set.Iic ((cdf (P.map W) x - p) / (1 - p))) := by
        rw [preimage_Iic_congr, ← map_measureReal_apply hUm measurableSet_Iic]
    _ = (volume.restrict (Set.Icc (0 : ℝ) 1)).real
        (Set.Iic ((cdf (P.map W) x - p) / (1 - p))) := by rw [hUmap]
    _ = volume.real (Set.Iic ((cdf (P.map W) x - p) / (1 - p)) ∩ Set.Icc (0 : ℝ) 1) :=
        measureReal_restrict_apply measurableSet_Iic
    _ = tailDistFn P p W x := by
        rw [cdf_map_distFn hWm]
        by_cases hcase : p ≤ distFn P W x
        · rw [volume_real_Iic_inter_Icc_of_mem
            (div_nonneg (by linarith) (by linarith))
            (div_le_one (by linarith : (0 : ℝ) < 1 - p) |>.mpr
              (sub_le_sub_right (distFn_le_one W x) p))]
          unfold tailDistFn
          rw [max_eq_left (show (0 : ℝ) ≤ distFn P W x - p by linarith)]
        · have hneg : (distFn P W x - p) / (1 - p) < 0 :=
            div_neg_of_neg_of_pos (by linarith) (by linarith)
          rw [volume_real_Iic_inter_Icc_of_neg hneg]
          unfold tailDistFn
          rw [max_eq_right (show distFn P W x - p ≤ 0 by linarith), zero_div]

end MainComputations


/-- **A convex function of a bounded risk is integrable.**
`X ∈ Linf P` has essential range inside `[-C, C]` for some `C`; a convex `φ : ℝ → ℝ` is
continuous, hence bounded by some `K` on `[-C, C]`; so `φ ∘ X` is a.e. bounded, measurable,
hence integrable (on any finite measure). -/
theorem integrable_comp_of_Linf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {φ : ℝ → ℝ}
    (hφconv : ConvexOn ℝ Set.univ φ) (hXm : Measurable X) (hX : X ∈ Linf P) :
    Integrable (fun ω => φ (X ω)) P := by
  obtain ⟨-, C, hC⟩ := hX
  have hφcont : Continuous φ := by
    have h := hφconv.continuousOn (C := Set.univ) isOpen_univ
    exact continuousOn_univ.mp h
  -- K := max |φ| on [-C, C] via compactness
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x ∈ Set.Icc (-C) C, |φ x| ≤ K := by
    have hcompact := isCompact_Icc (a := -C) (b := C)
    obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn hφcont.continuousOn
    exact ⟨K, fun x hx => by
      have := hK x hx
      simpa [Real.norm_eq_abs] using this⟩
  have hCnn : (0 : ℝ) ≤ C := by
    by_contra hneg
    push_neg at hneg
    have hnull : ∀ᵐ ω ∂P, False := by
      filter_upwards [hC] with ω hω
      have h1 : (0 : ℝ) ≤ |X ω| := abs_nonneg _
      linarith
    have := (ae_iff.mp hnull)
    simp at this
  have hKnn : (0 : ℝ) ≤ K := by
    have hmem : (0 : ℝ) ∈ Set.Icc (-C) C := ⟨by linarith [neg_nonpos.mpr hCnn], hCnn⟩
    exact le_trans (abs_nonneg _) (hK 0 hmem) |>.trans_eq (by simp)
  refine Integrable.of_bound (hφcont.measurable.comp hXm).aestronglyMeasurable K ?_
  filter_upwards [hC] with ω hω
  have hXω : X ω ∈ Set.Icc (-C) C := by
    have := abs_le.mp hω
    exact ⟨this.1, this.2⟩
  exact hK (X ω) hXω

/-! ## Coupling realizations via Mathlib's representation lemma (new in round 10) -/


/-- `essInfRV` is superadditive: `essInfRV X + essInfRV Y ≤ essInfRV (X+Y)`. -/
theorem essInfRV_add_le {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y) {C D : ℝ}
    (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) (hD : ∀ᵐ ω ∂P, |Y ω| ≤ D) :
    essInfRV P X + essInfRV P Y ≤ essInfRV P (fun ω => X ω + Y ω) := by
  have hsumm : Measurable (fun ω => X ω + Y ω) := hXm.add hYm
  have hsumC : ∀ᵐ ω ∂P, |(fun ω => X ω + Y ω) ω| ≤ C + D := by
    filter_upwards [hC, hD] with ω h1 h2
    calc |X ω + Y ω| ≤ |X ω| + |Y ω| := abs_add_le _ _
      _ ≤ C + D := by linarith
  refine le_csInf ⟨C + D, distFn_pos_of_ae_abs_le hsumm hsumC⟩ ?_
  intro z hz
  by_contra hlt
  rw [not_le] at hlt
  have hnullX : P {ω | X ω < essInfRV P X} = 0 := by
    have h := ae_iff.mp (ae_essInfRV_le (P := P) hC)
    rwa [show {ω | ¬ essInfRV P X ≤ X ω} = {ω | X ω < essInfRV P X} from by
      ext ω; simp only [Set.mem_ofPred_eq, not_le]] at h
  have hnullY : P {ω | Y ω < essInfRV P Y} = 0 := by
    have h := ae_iff.mp (ae_essInfRV_le (P := P) hD)
    rwa [show {ω | ¬ essInfRV P Y ≤ Y ω} = {ω | Y ω < essInfRV P Y} from by
      ext ω; simp only [Set.mem_ofPred_eq, not_le]] at h
  have hzero : P {ω | (fun ω => X ω + Y ω) ω ≤ z} = 0 := by
    refine measure_mono_null (t := {ω | X ω < essInfRV P X} ∪ {ω | Y ω < essInfRV P Y}) ?_ ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      obtain ⟨h1, h2⟩ := hcon
      linarith
    · exact measure_union_null hnullX hnullY
  have hz0 : distFn P (fun ω => X ω + Y ω) z = 0 := by
    unfold distFn
    rw [measureReal_eq_zero_iff]
    exact hzero
  have hz' : 0 < distFn P (fun ω => X ω + Y ω) z := hz
  rw [hz0] at hz'
  exact lt_irrefl 0 hz'

end TailRiskTheory.Generator


namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## Lower bound for convex combinations of essential infima -/

/-- **Lower bound for convex combinations of essential infima.** -/
theorem essInfRV_convex_le {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y) {C D : ℝ}
    (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) (hD : ∀ᵐ ω ∂P, |Y ω| ≤ D) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    lam * essInfRV P X + (1 - lam) * essInfRV P Y ≤
      essInfRV P (fun ω => lam * X ω + (1 - lam) * Y ω) := by
  set a := essInfRV P X with ha
  set b := essInfRV P Y with hb
  set W : Ω → ℝ := fun ω => lam * X ω + (1 - lam) * Y ω with hW
  have hWm : Measurable W := (hXm.const_mul lam).add (hYm.const_mul (1 - lam))
  have hWD : ∀ᵐ ω ∂P, |W ω| ≤ lam * C + (1 - lam) * D := by
    have h1 : (0:ℝ) ≤ 1 - lam := by linarith
    filter_upwards [hC, hD] with ω h1' h2'
    have hXle : |X ω| ≤ C := h1'
    have hYle : |Y ω| ≤ D := h2'
    calc |W ω| = |lam * X ω + (1 - lam) * Y ω| := rfl
      _ ≤ |lam * X ω| + |(1 - lam) * Y ω| := abs_add_le _ _
      _ = lam * |X ω| + (1 - lam) * |Y ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg h1]
      _ ≤ lam * C + (1 - lam) * D := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hXle hl0
          · exact mul_le_mul_of_nonneg_left hYle h1
  refine le_csInf ⟨lam * C + (1 - lam) * D, distFn_pos_of_ae_abs_le hWm hWD⟩ ?_
  intro z hz
  by_contra hlt
  rw [not_le] at hlt
  have hnullX : P {ω | X ω < a} = 0 := by
    have h := ae_iff.mp (ae_essInfRV_le (P := P) hC)
    rwa [show {ω | ¬ a ≤ X ω} = {ω | X ω < a} from by
      ext ω; simp only [Set.mem_ofPred_eq, not_le]] at h
  have hnullY : P {ω | Y ω < b} = 0 := by
    have h := ae_iff.mp (ae_essInfRV_le (P := P) hD)
    rwa [show {ω | ¬ b ≤ Y ω} = {ω | Y ω < b} from by
      ext ω; simp only [Set.mem_ofPred_eq, not_le]] at h
  have hzero : P {ω | W ω ≤ z} = 0 := by
    refine measure_mono_null (t := {ω | X ω < a} ∪ {ω | Y ω < b}) ?_ ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      obtain ⟨h1, h2⟩ := hcon
      have h3 : W ω = lam * X ω + (1 - lam) * Y ω := rfl
      have h4 : (0:ℝ) ≤ 1 - lam := by linarith
      nlinarith
    · exact measure_union_null hnullX hnullY
  have hz0 : distFn P W z = 0 := by
    unfold distFn
    rw [measureReal_eq_zero_iff]
    exact hzero
  have hz' : 0 < distFn P W z := hz
  rw [hz0] at hz'
  exact lt_irrefl 0 hz'

section CouplingRealize

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℝ}

/-- **Generic mixture criterion for `IsPTailOf`.** If `Z` has the mixture cdf
`p·1{e ≤ ·} + (1−p)·F_W` at a level `e ≤ essInfRV P W`, then `Z` is a `p`-tail
representative of `W`. -/
lemma isPTailOf_of_distFn_mix (hp0 : 0 < p) (hp1 : p < 1) {W Z : Ω → ℝ} {e : ℝ}
    (hZ : ∀ x : ℝ, distFn P Z x =
      p * (if e ≤ x then (1 : ℝ) else 0) + (1 - p) * distFn P W x)
    (hWm : Measurable W) (C : ℝ) (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) (he : e ≤ essInfRV P W) :
    IsPTailOf P p Z W := by
  intro x
  unfold tailDistFn
  rw [hZ x]
  by_cases hxc : e ≤ x
  · rw [if_pos hxc]
    have hF : 0 ≤ distFn P W x := distFn_nonneg W x
    have hFx : distFn P W x ≤ 1 := distFn_le_one W x
    rw [max_eq_left (by nlinarith [hF] : (0 : ℝ) ≤ p * 1 + (1 - p) * distFn P W x - p)]
    have hnum : p * 1 + (1 - p) * distFn P W x - p = (1 - p) * distFn P W x := by ring
    rw [hnum, mul_div_cancel_left₀ _ (by linarith : (1 : ℝ) - p ≠ 0)]
  · rw [if_neg hxc]
    have hFx : distFn P W x = 0 :=
      distFn_eq_zero_of_ae_ge (ae_essInfRV_le hWC) x (lt_of_lt_of_le (lt_of_not_ge hxc) he)
    rw [hFx]
    have hmax0 : max (p * 0 + (1 - p) * 0 - p) 0 = 0 :=
      max_eq_right (by simp; linarith)
    rw [max_eq_right (by simp; linarith)]
    simp

/-- **Boundedness from a mixture law.** If `P.map Z` is the mixture
`ofReal p • dirac e + ofReal (1−p) • P.map W` with `e` in range and `W` bounded by
`C`, then `Z ∈ Linf P` (bound `max |e| |C|`). -/
lemma linf_of_map_mix (hp0 : 0 < p) (hp1 : p < 1) {W Z : Ω → ℝ} (hZm : Measurable Z)
    {e : ℝ} (hmap : P.map Z =
      ENNReal.ofReal p • Measure.dirac e + ENNReal.ofReal (1 - p) • P.map W)
    (hWm : Measurable W) (C : ℝ) (hWC : ∀ᵐ ω ∂P, |W ω| ≤ C) (heC : |e| ≤ C) :
    Z ∈ Linf P := by
  refine ⟨hZm, ⟨C, ?_⟩⟩
  have hnull : (P.map Z) {x : ℝ | C < ‖x‖} = 0 := by
    rw [hmap]
    have hdirac : (Measure.dirac e) {x : ℝ | C < ‖x‖} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_norm)]
      apply Set.indicator_of_notMem
      simp only [Set.mem_setOf_eq]
      rw [Real.norm_eq_abs]
      exact not_lt.mpr heC
    have hmap0 : (P.map W) {x : ℝ | C < ‖x‖} = 0 := by
      rw [Measure.map_apply hWm (measurableSet_lt measurable_const measurable_norm),
        measure_eq_zero_iff_ae_notMem]
      filter_upwards [hWC] with ω hω
      show ¬ (C < ‖W ω‖)
      rw [Real.norm_eq_abs]
      exact not_lt.mpr hω
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hdirac, hmap0]
    simp
  have hset : {ω : Ω | C < |Z ω|} = Z ⁻¹' {x : ℝ | C < ‖x‖} := rfl
  have hP0 : P {ω : Ω | C < |Z ω|} = 0 := by
    rw [hset, ← Measure.map_apply hZm (measurableSet_lt measurable_const measurable_norm)]
    exact hnull
  rw [ae_iff]
  have hcompl : {ω : Ω | ¬ |Z ω| ≤ C} = {ω : Ω | C < ‖Z ω‖} := by
    ext ω
    simp only [Set.mem_setOf_eq, not_le]
    rw [Real.norm_eq_abs]
  rw [hcompl]
  exact hP0

end CouplingRealize

end TailRiskTheory.Generator

namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)
open unitInterval

/-! ## The unconditional subadditive lift kernel -/

section SubKernel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma exists_prob_map_unitInterval (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    ∃ Φ : I → ℝ × ℝ, Measurable Φ ∧ (volume : Measure I).map Φ = π :=
  MeasureTheory.Measure.exists_measurable_map_eq π

/-- Pushforward of `P` under a clamped uniform into `I` is `volume`. -/
lemma map_clamped_uniform (U : Ω → ℝ) (hUm : Measurable U)
    (hUmap : P.map U = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∃ V : Ω → I, Measurable V ∧ P.map V = (volume : Measure I) ∧
      (fun ω => ((V ω : I) : ℝ)) =ᵐ[P] U := by
  classical
  set Uc : Ω → ℝ := fun ω => min (max (U ω) 0) 1 with hUcdef
  have hUcm : Measurable Uc := (hUm.max measurable_const).min measurable_const
  have hUmem : ∀ ω, Uc ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro ω
    constructor
    · exact le_min (le_max_right _ _) zero_le_one
    · exact min_le_right _ _
  refine ⟨fun ω => ⟨Uc ω, hUmem ω⟩, hUcm.subtype_mk, ?_, ?_⟩
  · -- `P.map V = volume` on `I`, by uniqueness of pushforward under subtype coe
    have hcoe : ((P.map (fun ω => (⟨Uc ω, hUmem ω⟩ : I))).map ((↑) : I → ℝ)) =
        volume.restrict (Set.Icc (0 : ℝ) 1) := by
      rw [Measure.map_map measurable_subtype_coe hUcm.subtype_mk]
      have hcomp : (Subtype.val ∘ (fun ω => (⟨Uc ω, hUmem ω⟩ : I))) = Uc := rfl
      rw [hcomp]
      have hUae : Uc =ᵐ[P] U := by
        have hmem : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0 : ℝ) 1 := by
          rw [ae_iff]
          have h0 : (P.map U) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
            rw [hUmap]
            simp
          rw [Measure.map_apply hUm measurableSet_Icc.compl] at h0
          exact h0
        filter_upwards [hmem] with ω hω
        show min (max (U ω) 0) 1 = U ω
        rw [max_eq_left hω.1, min_eq_left hω.2]
      rw [Measure.map_congr hUae]
      exact hUmap
    have hvolcoe : ((volume : Measure I).map ((↑) : I → ℝ)) =
        volume.restrict (Set.Icc (0 : ℝ) 1) := measurePreserving_coe.map_eq
    -- injectivity of pushforward under `coe`
    have hinj : Function.Injective (fun μ : Measure I => μ.map ((↑) : I → ℝ)) :=
      MeasurableEmbedding.map_injective (MeasurableEmbedding.subtype_coe measurableSet_Icc)
    exact hinj (by simp only []; rw [hcoe, hvolcoe])
  · have hmem : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      have h0 : (P.map U) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
        rw [hUmap]
        simp
      rw [Measure.map_apply hUm measurableSet_Icc.compl] at h0
      exact h0
    filter_upwards [hmem] with ω hω
    show min (max (U ω) 0) 1 = U ω
    rw [max_eq_left hω.1, min_eq_left hω.2]

/-- **Unconditional subadditive lift kernel.** On an atomless space, given `0 < p < 1`
and a subadditive `rho`, any `A B ∈ L∞` admit mixture representatives `LA LB LC`
with `LC = LA + LB` pointwise and `rho LC ≤ rho LA + rho LB`. The coupling law is
`π = p·δ_{(c_A,c_B)} + (1−p)·law(A,B)` with `c_A + c_B = essInf(A+B)`,
`c_A ≤ essInf A`, `c_B ≤ essInf B`; Mathlib's representation lemma realizes `π`
as a pushforward of Lebesgue on `[0,1]`, transported to `Ω` through a uniform. -/
theorem convex_kernel_proof (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hconv : TailRiskTheory.Generator.IsConvexRM P rho)
    (X Y : Ω → ℝ) (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    ∃ (LX LY LC : Ω → ℝ), LX ∈ Linf P ∧ LY ∈ Linf P ∧ LC ∈ Linf P ∧
      TailRiskTheory.Generator.IsPTailOf P p LX X ∧
      TailRiskTheory.Generator.IsPTailOf P p LY Y ∧
      TailRiskTheory.Generator.IsPTailOf P p LC (fun ω => lam * X ω + (1 - lam) * Y ω) ∧
      rho LC ≤ lam * rho LX + (1 - lam) * rho LY := by
  -- uniform on Ω, transported into the unit interval
  have h0mem : (fun _ : Ω => (0 : ℝ)) ∈ TailRiskSharing.VaRConv.L0 := measurable_const
  obtain ⟨U, hUm, hUmap, -⟩ :=
    TailRiskSharing.VaRTail.exists_quantile_uniform P hP (fun _ => (0 : ℝ)) h0mem
  obtain ⟨V, hVm, hVmap, -⟩ := map_clamped_uniform U hUm hUmap
  -- destructure the bounded risks
  obtain ⟨hXm, CX, hCX⟩ := hX
  obtain ⟨hYm, CY, hCY⟩ := hY
  have hXsave : X ∈ Linf P := ⟨hXm, CX, hCX⟩
  have hYsave : Y ∈ Linf P := ⟨hYm, CY, hCY⟩
  have hCmem : (fun ω => lam * X ω + (1 - lam) * Y ω) ∈ Linf P := by
    have h1 : (fun ω => lam * X ω) ∈ Linf P := Linf_const_mul hXsave lam
    have h2 : (fun ω => (1 - lam) * Y ω) ∈ Linf P := Linf_const_mul hYsave (1 - lam)
    exact Linf_add h1 h2
  obtain ⟨hCm, CC, hCC⟩ := hCmem
  -- bottom levels and their convex combination
  set cX : ℝ := essInfRV P X with hcXdef
  set cY : ℝ := essInfRV P Y with hcYdef
  have hconv_le : lam * cX + (1 - lam) * cY ≤
      essInfRV P (fun ω => lam * X ω + (1 - lam) * Y ω) :=
    essInfRV_convex_le hXm hYm hCX hCY hl0 hl1
  -- the coupling law
  set π : Measure (ℝ × ℝ) :=
    ENNReal.ofReal p • Measure.dirac (cX, cY) +
      ENNReal.ofReal (1 - p) • P.map (fun ω => (X ω, Y ω)) with hπdef
  have hpairm : Measurable (fun ω => (X ω, Y ω)) := hXm.prodMk hYm
  haveI : IsProbabilityMeasure (P.map (fun ω => (X ω, Y ω))) :=
    Measure.isProbabilityMeasure_map hpairm.aemeasurable
  haveI : IsProbabilityMeasure π := by
    constructor
    have hduniv : (Measure.dirac (cX, cY)) Set.univ = 1 := by simp
    rw [hπdef, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hduniv, measure_univ]
    simp only [smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0.le (by linarith : (0 : ℝ) ≤ 1 - p)]
    simp
  obtain ⟨Φ, hΦm, hΦmap⟩ := exists_prob_map_unitInterval π
  -- the representatives
  set LX : Ω → ℝ := fun ω => (Φ (V ω)).1 with hLXdef
  set LY : Ω → ℝ := fun ω => (Φ (V ω)).2 with hLYdef
  set LC : Ω → ℝ := fun ω => lam * LX ω + (1 - lam) * LY ω with hLCdef
  have hVΦm : Measurable (fun ω => Φ (V ω)) := hΦm.comp hVm
  have hLXm : Measurable LX := measurable_fst.comp hVΦm
  have hLYm : Measurable LY := measurable_snd.comp hVΦm
  -- laws of the realizations
  have hJV : P.map (fun ω => Φ (V ω)) = π := by
    rw [← hΦmap, ← hVmap, Measure.map_map hΦm hVm]
    rfl
  have hmargX : P.map LX =
      ENNReal.ofReal p • Measure.dirac cX + ENNReal.ofReal (1 - p) • P.map X := by
    have e1 : P.map LX = π.map Prod.fst := by
      rw [hLXdef, ← hJV, Measure.map_map measurable_fst hVΦm]
      rfl
    rw [e1, hπdef, Measure.map_add _ _ measurable_fst]
    congr 1
    · rw [Measure.map_smul, Measure.map_dirac' measurable_fst]
    · rw [Measure.map_smul, Measure.map_map measurable_fst hpairm]
      rfl
  have hmargY : P.map LY =
      ENNReal.ofReal p • Measure.dirac cY + ENNReal.ofReal (1 - p) • P.map Y := by
    have e1 : P.map LY = π.map Prod.snd := by
      rw [hLYdef, ← hJV, Measure.map_map measurable_snd hVΦm]
      rfl
    rw [e1, hπdef, Measure.map_add _ _ measurable_snd]
    congr 1
    · rw [Measure.map_smul, Measure.map_dirac' measurable_snd]
    · rw [Measure.map_smul, Measure.map_map measurable_snd hpairm]
      rfl
  have hcombom : Measurable (fun z : ℝ × ℝ => lam * z.1 + (1 - lam) * z.2) :=
    (measurable_fst.const_mul lam).add (measurable_snd.const_mul (1 - lam))
  have hcombolaw : P.map LC =
      ENNReal.ofReal p • Measure.dirac (lam * cX + (1 - lam) * cY) +
        ENNReal.ofReal (1 - p) • P.map (fun ω => lam * X ω + (1 - lam) * Y ω) := by
    have e1 : P.map LC = π.map (fun z => lam * z.1 + (1 - lam) * z.2) := by
      rw [hLCdef, ← hJV, Measure.map_map hcombom hVΦm]
      rfl
    rw [e1, hπdef, Measure.map_add _ _ hcombom]
    congr 1
    · rw [Measure.map_smul, Measure.map_dirac' hcombom]
    · rw [Measure.map_smul]
      congr 1
      exact Measure.map_map hcombom hpairm
  -- a common bound `M` for the levels and the risks
  set M : ℝ := |CX| + |CY| + |CC| with hMdef
  have hMnn : (0 : ℝ) ≤ M := by positivity
  have hCXle : |CX| ≤ M := by
    rw [hMdef]; have := abs_nonneg CY; have := abs_nonneg CC; linarith
  have hCYle : |CY| ≤ M := by
    rw [hMdef]; have := abs_nonneg CX; have := abs_nonneg CC; linarith
  have hCCle : |CC| ≤ M := by
    rw [hMdef]; have := abs_nonneg CX; have := abs_nonneg CY; linarith
  have hessX : |essInfRV P X| ≤ |CX| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := neg_C_le_essInfRV hXm CX hCX
      have h2 := le_abs_self CX
      linarith
    · exact le_trans (essInfRV_le_bound hXm CX hCX) (le_abs_self CX)
  have hessY : |essInfRV P Y| ≤ |CY| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := neg_C_le_essInfRV hYm CY hCY
      have h2 := le_abs_self CY
      linarith
    · exact le_trans (essInfRV_le_bound hYm CY hCY) (le_abs_self CY)
  have hcXabsM : |cX| ≤ M := le_trans hessX hCXle
  have hcYabsM : |cY| ≤ M := le_trans hessY hCYle
  have hccomboabsM : |lam * cX + (1 - lam) * cY| ≤ M := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - lam)]
    have h1 : lam * |cX| ≤ lam * M := mul_le_mul_of_nonneg_left hcXabsM hl0
    have h2 : (1 - lam) * |cY| ≤ (1 - lam) * M :=
      mul_le_mul_of_nonneg_left hcYabsM (by linarith : (0:ℝ) ≤ 1 - lam)
    linarith
  -- boundedness transferred to the common bound `M`
  have hMX : ∀ᵐ ω ∂P, |X ω| ≤ M := by
    filter_upwards [hCX] with ω hω
    exact le_trans hω (le_trans (le_abs_self CX) hCXle)
  have hMY : ∀ᵐ ω ∂P, |Y ω| ≤ M := by
    filter_upwards [hCY] with ω hω
    exact le_trans hω (le_trans (le_abs_self CY) hCYle)
  have hMC : ∀ᵐ ω ∂P, |(fun ω => lam * X ω + (1 - lam) * Y ω) ω| ≤ M := by
    filter_upwards [hCC] with ω hω
    exact le_trans hω (le_trans (le_abs_self CC) hCCle)
  -- Linf memberships via the mixture laws
  have hLXmem : LX ∈ Linf P :=
    linf_of_map_mix hp0 hp1 hLXm hmargX hXm M hMX hcXabsM
  have hLYmem : LY ∈ Linf P :=
    linf_of_map_mix hp0 hp1 hLYm hmargY hYm M hMY hcYabsM
  have hLCmem : LC ∈ Linf P := by
    rw [hLCdef]
    have h1 : (fun ω => lam * LX ω) ∈ Linf P := Linf_const_mul hLXmem lam
    have h2 : (fun ω => (1 - lam) * LY ω) ∈ Linf P := Linf_const_mul hLYmem (1 - lam)
    exact Linf_add h1 h2
  -- mixture cdf identities for the three representatives
  have hprobX : IsProbabilityMeasure (P.map X) :=
    Measure.isProbabilityMeasure_map hXm.aemeasurable
  have hprobY : IsProbabilityMeasure (P.map Y) :=
    Measure.isProbabilityMeasure_map hYm.aemeasurable
  have hprobC : IsProbabilityMeasure (P.map (fun ω => lam * X ω + (1 - lam) * Y ω)) :=
    Measure.isProbabilityMeasure_map hCm.aemeasurable
  have hdistX : ∀ x : ℝ, distFn P LX x =
      p * (if cX ≤ x then (1 : ℝ) else 0) + (1 - p) * distFn P X x := by
    intro x
    haveI := hprobX
    have hm : P.map LX = mixMeasure p cX (P.map X) := hmargX
    rw [← cdf_map_distFn hLXm x, hm, cdf_mixMeasure hp0 hp1 cX (P.map X) x,
      measure_map_Iic_distFn hXm]
  have hdistY : ∀ x : ℝ, distFn P LY x =
      p * (if cY ≤ x then (1 : ℝ) else 0) + (1 - p) * distFn P Y x := by
    intro x
    haveI := hprobY
    have hm : P.map LY = mixMeasure p cY (P.map Y) := hmargY
    rw [← cdf_map_distFn hLYm x, hm, cdf_mixMeasure hp0 hp1 cY (P.map Y) x,
      measure_map_Iic_distFn hYm]
  have hdistC : ∀ x : ℝ, distFn P LC x =
      p * (if lam * cX + (1 - lam) * cY ≤ x then (1 : ℝ) else 0) +
        (1 - p) * distFn P (fun ω => lam * X ω + (1 - lam) * Y ω) x := by
    intro x
    haveI := hprobC
    have hLCm : Measurable LC := by
      rw [hLCdef]
      exact (hLXm.const_mul lam).add (hLYm.const_mul (1 - lam))
    have hm : P.map LC = mixMeasure p (lam * cX + (1 - lam) * cY)
        (P.map (fun ω => lam * X ω + (1 - lam) * Y ω)) := hcombolaw
    rw [← cdf_map_distFn hLCm x, hm,
      cdf_mixMeasure hp0 hp1 (lam * cX + (1 - lam) * cY)
        (P.map (fun ω => lam * X ω + (1 - lam) * Y ω)) x,
      measure_map_Iic_distFn hCm]
  -- assemble
  refine ⟨LX, LY, LC, hLXmem, hLYmem, hLCmem, ?_, ?_, ?_, ?_⟩
  · exact isPTailOf_of_distFn_mix hp0 hp1 hdistX hXm M hMX le_rfl
  · exact isPTailOf_of_distFn_mix hp0 hp1 hdistY hYm M hMY le_rfl
  · exact isPTailOf_of_distFn_mix hp0 hp1 hdistC hCm M hMC hconv_le
  · rw [hLCdef]
    exact hconv LX hLXmem LY hLYmem lam hl0 hl1

end SubKernel

end TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.TailConv (Linf)

/-- **Unconditional subadditive lift kernel.** -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hconv : TailRiskTheory.Generator.IsConvexRM P rho)
    (X Y : Ω → ℝ) (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    ∃ (LX LY LC : Ω → ℝ), LX ∈ Linf P ∧ LY ∈ Linf P ∧ LC ∈ Linf P ∧
      TailRiskTheory.Generator.IsPTailOf P p LX X ∧
      TailRiskTheory.Generator.IsPTailOf P p LY Y ∧
      TailRiskTheory.Generator.IsPTailOf P p LC (fun ω => lam * X ω + (1 - lam) * Y ω) ∧
      rho LC ≤ lam * rho LX + (1 - lam) * rho LY :=
  TailRiskTheory.Generator.convex_kernel_proof hP p hp0 hp1 rho hconv X Y hX hY lam hl0 hl1

#print axioms solution
