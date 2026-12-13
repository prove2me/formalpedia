-- Prove2me | solution 1 for TailRiskTheory.Generator.convex_kernel_of_indep_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-13T04:51:47.271262+00:00
-- url     : https://prove2.me/submissions/2bf6a13e-3145-437e-a5ba-7f6ec4006f52

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model

/-!
# Direct proof of `TailRiskTheory.Generator.convex_kernel_of_indep_bernoulli` (gated convex kernel)

The bottom-mass machinery (Eq. (14) `isPTailOf_of_bottom_mass`, `bottomMix`, essential-infimum
calculus incl. `essInfRV_convex_le`, `Linf` closure incl. `Linf_convex`) is inlined verbatim
from the banked sorry-free development `actuarial_work/tailrisk/attempt_1ii/Solution_theorem_1_ii.lean`
(Mathlib `0df444a`); the gated convex kernel assembly at the end is the new code. No platform
imports are needed.

Argument order: the platform definition is `IsPTailOf P p X Z := distFn Z = tailDistFn X`
(base `X` first, representative `Z` second); the banked `isPTailOf_bottomMix` concludes
`IsPTailOf P p (bottomMix B c X) X`, matching the platform kernel conclusion form
`IsPTailOf P p LX X` (representative first) verbatim. This gated theorem uses that form.
-/

namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Basic closure properties of `Linf P` -/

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

theorem Linf_convex {X Y : Ω → ℝ} (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (fun ω => lam * X ω + (1 - lam) * Y ω) ∈ Linf P := by
  obtain ⟨hXm, C, hC⟩ := hX
  obtain ⟨hYm, D, hD⟩ := hY
  refine ⟨?_, ⟨lam * C + (1 - lam) * D, ?_⟩⟩
  · exact (hXm.const_mul lam).add (hYm.const_mul (1 - lam))
  · have h1 : (0:ℝ) ≤ 1 - lam := by linarith
    filter_upwards [hC, hD] with ω h1' h2
    have hXle : |X ω| ≤ C := h1'
    have hYle : |Y ω| ≤ D := h2
    calc |lam * X ω + (1 - lam) * Y ω|
        ≤ |lam * X ω| + |(1 - lam) * Y ω| := abs_add_le _ _
      _ = lam * |X ω| + (1 - lam) * |Y ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg h1]
      _ ≤ lam * C + (1 - lam) * D := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hXle hl0
          · exact mul_le_mul_of_nonneg_left hYle h1

/-! ## The transfer step: `ρ*` at `X` is `ρ` at any tail-realiser of `X` -/

/-- The generator of a `p`-tail pair reads off `ρ` at any `p`-tail representative. -/
theorem rhoStar_eq_rho {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    {X Xt : Ω → ℝ} (hXt : Xt ∈ Linf P) (hX : X ∈ Linf P) (h : IsPTailOf P p Xt X) :
    rhoStar X = rho Xt :=
  (hpair.2 Xt hXt X hX h).symm

/-! ## Transfer of the three properties -/

/-- **Reduction for subadditivity.** If every pair of risks is dominated, tail-wise, by a pair
whose sum has the tail law of the sum, then subadditivity passes from `ρ` to `ρ*`. -/
theorem subadditive_transfer {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    (hSub : IsSubadditive P rho)
    (hreal : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
      IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧
        IsPTailOf P p (fun ω => Xt ω + Yt ω) (fun ω => X ω + Y ω)) :
    IsSubadditive P rhoStar := by
  intro X hX Y hY
  obtain ⟨Xt, hXt, Yt, hYt, h1, h2, h3⟩ := hreal X hX Y hY
  have hsumX : (fun ω => X ω + Y ω) ∈ Linf P := Linf_add hX hY
  have hsumT : (fun ω => Xt ω + Yt ω) ∈ Linf P := Linf_add hXt hYt
  calc rhoStar (fun ω => X ω + Y ω) = rho (fun ω => Xt ω + Yt ω) :=
        rhoStar_eq_rho hpair hsumT hsumX h3
    _ ≤ rho Xt + rho Yt := hSub Xt hXt Yt hYt
    _ = rhoStar X + rhoStar Y := by
        rw [rhoStar_eq_rho hpair hXt hX h1, rhoStar_eq_rho hpair hYt hY h2]

/-- **Reduction for convexity.** -/
theorem convex_transfer {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    (hConv : IsConvexRM P rho)
    (hreal : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
        IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧
          IsPTailOf P p (fun ω => lam * Xt ω + (1 - lam) * Yt ω)
            (fun ω => lam * X ω + (1 - lam) * Y ω)) :
    IsConvexRM P rhoStar := by
  intro X hX Y hY lam hl0 hl1
  obtain ⟨Xt, hXt, Yt, hYt, h1, h2, h3⟩ := hreal X hX Y hY lam hl0 hl1
  have hcX : (fun ω => lam * X ω + (1 - lam) * Y ω) ∈ Linf P := Linf_convex hX hY lam hl0 hl1
  have hcT : (fun ω => lam * Xt ω + (1 - lam) * Yt ω) ∈ Linf P := Linf_convex hXt hYt lam hl0 hl1
  calc rhoStar (fun ω => lam * X ω + (1 - lam) * Y ω)
        = rho (fun ω => lam * Xt ω + (1 - lam) * Yt ω) := rhoStar_eq_rho hpair hcT hcX h3
    _ ≤ lam * rho Xt + (1 - lam) * rho Yt := hConv Xt hXt Yt hYt lam hl0 hl1
    _ = lam * rhoStar X + (1 - lam) * rhoStar Y := by
        rw [rhoStar_eq_rho hpair hXt hX h1, rhoStar_eq_rho hpair hYt hY h2]

/-- **Reduction for `≺cx`-monotonicity.** -/
theorem cxmonotone_transfer {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    (hCx : IsCxMonotone P rho)
    (hreal : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, CxOrder P X Y →
      ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
        IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧ CxOrder P Xt Yt) :
    IsCxMonotone P rhoStar := by
  intro X hX Y hY hXY
  obtain ⟨Xt, hXt, Yt, hYt, h1, h2, h3⟩ := hreal X hX Y hY hXY
  calc rhoStar X = rho Xt := rhoStar_eq_rho hpair hXt hX h1
    _ ≤ rho Yt := hCx Xt hXt Yt hYt h3
    _ = rhoStar Y := (rhoStar_eq_rho hpair hYt hY h2).symm

end TailRiskTheory.Generator


namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## Elementary facts about `distFn` -/

theorem distFn_mono {X : Ω → ℝ} {x y : ℝ} (h : x ≤ y) : distFn P X x ≤ distFn P X y :=
  measureReal_mono (Set.ofPred_subset_ofPred.mpr (fun ω hω => le_trans hω h))

theorem distFn_nonneg (X : Ω → ℝ) (x : ℝ) : 0 ≤ distFn P X x := measureReal_nonneg

/-! ## Two-sided control of `distFn` from an essential bound -/

/-- If `|X| ≤ C` a.e. then `F_X` is already `1` at `C`, hence positive there. -/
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
    rw [MeasureTheory.measureReal_def, hone]
    norm_num
  rw [h1] at hle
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

/-! ## `essInfRV` is a lower bound almost surely -/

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

/-! ## Superadditivity of the essential infimum -/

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

/-! ## The missing existence hypothesis, stated precisely -/

/-- The tail-realisation hypothesis needed for Theorem 1 (ii), for all three properties. -/
structure TailRealizable (P : Measure Ω) (p : ℝ) : Prop where
  /-- a pair of risks with a prescribed sum law has a tail-realising pair whose sum realises
  the sum's tail law -/
  add : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
    IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧
      IsPTailOf P p (fun ω => Xt ω + Yt ω) (fun ω => X ω + Y ω)
  /-- the same for convex combinations -/
  convex : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
      IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧
        IsPTailOf P p (fun ω => lam * Xt ω + (1 - lam) * Yt ω)
          (fun ω => lam * X ω + (1 - lam) * Y ω)
  /-- tail realisers that preserve the convex order -/
  cx : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, CxOrder P X Y →
    ∃ Xt ∈ Linf P, ∃ Yt ∈ Linf P,
      IsPTailOf P p Xt X ∧ IsPTailOf P p Yt Y ∧ CxOrder P Xt Yt

/-- **Theorem 1 (ii), reduced to the tail-realisation hypothesis.** -/
theorem theorem_1_ii_of_tailRealizable {p : ℝ} {rho rhoStar : (Ω → ℝ) → ℝ}
    (hpair : IsPTailPair P p rho rhoStar) (hreal : TailRealizable P p) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) :=
  ⟨fun h => subadditive_transfer hpair h hreal.add,
   fun h => convex_transfer hpair h hreal.convex,
   fun h => cxmonotone_transfer hpair h hreal.cx⟩

end TailRiskTheory.Generator


namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## Moving `p` mass to (or below) the bottom does not change the `p`-tail -/

/-- Paper Eq. (14) at the level of distribution functions: for `B ∼ Bern(p)` independent of `X`
and any `c ≤ ess-inf X`, the `p`-tail of `c·B + X·(1-B)` is the law of `X` itself. -/
theorem distFn_cdf_mixture {B X : Ω → ℝ} {C : ℝ} {p c : ℝ}
    (hBm : Measurable B) (hB01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    (hBp : P.real {ω | B ω = 1} = p)
    (hXm : Measurable X) (hind : IndepFun B X P)
    (hbound : ∀ᵐ ω ∂P, |X ω| ≤ C) (hc : c ≤ essInfRV P X) (x : ℝ) :
    distFn P (fun ω => c * B ω + X ω * (1 - B ω)) x
      = p * (if c ≤ x then 1 else 0) + (1 - p) * distFn P X x := by
  set S1 : Set Ω := {ω | B ω = 1} with hS1
  set S0 : Set Ω := {ω | B ω = 0} with hS0
  set SX : Set Ω := {ω | X ω ≤ x} with hSX
  have hS1m : MeasurableSet S1 := hBm (measurableSet_singleton 1)
  have hS0m : MeasurableSet S0 := hBm (measurableSet_singleton 0)
  have hSXm : MeasurableSet SX := hXm measurableSet_Iic
  have hdisj : Disjoint S1 S0 := by
    rw [Set.disjoint_left]
    intro ω h1 h0
    rw [hS1, Set.mem_ofPred_eq] at h1
    rw [hS0, Set.mem_ofPred_eq] at h0
    rw [h1] at h0
    exact one_ne_zero h0
  have hunion : S1 ∪ S0 = Set.univ := by
    ext ω
    simp only [hS1, hS0, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases hB01 ω with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hp1 : P.real S1 = p := hBp
  have hp0 : P.real S0 = 1 - p := by
    have h := measureReal_union (μ := P) (s₁ := S1) (s₂ := S0) hdisj hS0m
    rw [hunion] at h
    have hone : P.real Set.univ = 1 := by
      rw [MeasureTheory.measureReal_def, measure_univ]
      norm_num
    rw [hone] at h
    linarith
  have hInd : P (S0 ∩ SX) = P S0 * P SX := by
    have h := hind.measure_inter_preimage_eq_mul (s := ({0} : Set ℝ)) (t := Set.Iic x)
      (measurableSet_singleton 0) measurableSet_Iic
    simpa [hS0, hSX, Set.preimage, Set.mem_singleton_iff, Set.mem_Iic] using h
  have hpind : P.real (S0 ∩ SX) = (1 - p) * distFn P X x := by
    have h1 : P.real (S0 ∩ SX) = P.real S0 * P.real SX := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        MeasureTheory.measureReal_def, hInd, ENNReal.toReal_mul]
    have h2 : P.real SX = distFn P X x := rfl
    rw [h1, hp0, h2]
  by_cases hcx : c ≤ x
  · -- the level set is `S1 ∪ (S0 ∩ SX)`
    have hset : {ω | c * B ω + X ω * (1 - B ω) ≤ x} = S1 ∪ (S0 ∩ SX) := by
      ext ω
      simp only [hS1, hS0, hSX, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro h
        rcases hB01 ω with hb | hb
        · right
          refine ⟨hb, ?_⟩
          have hV : c * B ω + X ω * (1 - B ω) = X ω := by simp [hb]
          rwa [hV] at h
        · left
          exact hb
      · rintro (hb | ⟨hb, hx⟩)
        · have hV : c * B ω + X ω * (1 - B ω) = c := by simp [hb]
          rw [hV]; exact hcx
        · have hV : c * B ω + X ω * (1 - B ω) = X ω := by simp [hb]
          rw [hV]; exact hx
    have hdisj2 : Disjoint S1 (S0 ∩ SX) := hdisj.mono_right Set.inter_subset_left
    have hmeas2 : MeasurableSet (S0 ∩ SX) := hS0m.inter hSXm
    calc distFn P (fun ω => c * B ω + X ω * (1 - B ω)) x
        = P.real (S1 ∪ (S0 ∩ SX)) := by
          unfold distFn; rw [hset]
      _ = P.real S1 + P.real (S0 ∩ SX) := measureReal_union hdisj2 hmeas2
      _ = p * (if c ≤ x then 1 else 0) + (1 - p) * distFn P X x := by
          rw [hp1, hpind, if_pos hcx]; ring
  · -- the level set is `S0 ∩ SX`
    have hset : {ω | c * B ω + X ω * (1 - B ω) ≤ x} = S0 ∩ SX := by
      ext ω
      simp only [hS0, hSX, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h
        rcases hB01 ω with hb | hb
        · refine ⟨hb, ?_⟩
          have hV : c * B ω + X ω * (1 - B ω) = X ω := by simp [hb]
          rwa [hV] at h
        · exfalso
          have hV : c * B ω + X ω * (1 - B ω) = c := by simp [hb]
          rw [hV] at h
          exact hcx h
      · rintro ⟨hb, hx⟩
        have hV : c * B ω + X ω * (1 - B ω) = X ω := by simp [hb]
        rw [hV]; exact hx
    calc distFn P (fun ω => c * B ω + X ω * (1 - B ω)) x
        = P.real (S0 ∩ SX) := by
          unfold distFn; rw [hset]
      _ = p * (if c ≤ x then 1 else 0) + (1 - p) * distFn P X x := by
          rw [hpind, if_neg hcx]; ring

/-- Paper Eq. (14): the `p`-tail of `c·B + X·(1-B)` has the law of `X`. -/
theorem isPTailOf_of_bottom_mass {B X : Ω → ℝ} {C : ℝ} {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hBm : Measurable B) (hB01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    (hBp : P.real {ω | B ω = 1} = p)
    (hXm : Measurable X) (hind : IndepFun B X P)
    (hbound : ∀ᵐ ω ∂P, |X ω| ≤ C) (hc : c ≤ essInfRV P X) :
    IsPTailOf P p (fun ω => c * B ω + X ω * (1 - B ω)) X := by
  intro x
  have hcdf := distFn_cdf_mixture hBm hB01 hBp hXm hind hbound hc x
  unfold tailDistFn
  rw [hcdf]
  rcases le_or_gt (essInfRV P X) x with hge | hlt
  · -- above the essential infimum: the mixture CDF exceeds `p`
    have hcx : c ≤ x := le_trans hc hge
    have hFX : 0 ≤ distFn P X x := distFn_nonneg X x
    rw [if_pos hcx]
    have hsub : p * 1 + (1 - p) * distFn P X x - p = (1 - p) * distFn P X x := by ring
    rw [hsub, max_eq_left (by nlinarith)]
    have hne : (1:ℝ) - p ≠ 0 := by linarith
    field_simp
  · -- below the essential infimum: `F_X` vanishes and the CDF stays at most `p`
    have hFX : distFn P X x = 0 := distFn_eq_zero_of_lt_essInfRV hbound hlt
    rw [hFX]
    have hle1 : (if c ≤ x then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
    have hnp : p * (if c ≤ x then (1:ℝ) else 0) + (1 - p) * 0 - p ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hle1 (le_of_lt hp0)]
    rw [max_eq_right hnp]
    simp

end TailRiskTheory.Generator


namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The paper's construction `ω ↦ c·B(ω) + X(ω)·(1-B(ω))`: place mass `p` at (or below) `c`. -/
noncomputable def bottomMix (B : Ω → ℝ) (c : ℝ) (X : Ω → ℝ) : Ω → ℝ :=
  fun ω => c * B ω + X ω * (1 - B ω)

theorem bottomMix_add (B : Ω → ℝ) (c d : ℝ) (X Y : Ω → ℝ) :
    (fun ω => bottomMix B c X ω + bottomMix B d Y ω)
      = bottomMix B (c + d) (fun ω => X ω + Y ω) := by
  funext ω
  simp only [bottomMix]
  ring

theorem bottomMix_convex (B : Ω → ℝ) (c d lam : ℝ) (X Y : Ω → ℝ) :
    (fun ω => lam * bottomMix B c X ω + (1 - lam) * bottomMix B d Y ω)
      = bottomMix B (lam * c + (1 - lam) * d) (fun ω => lam * X ω + (1 - lam) * Y ω) := by
  funext ω
  simp only [bottomMix]
  ring

theorem bottomMix_mem_Linf {B X : Ω → ℝ} (hBm : Measurable B) (hB01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    {c : ℝ} (hX : X ∈ Linf P) : bottomMix B c X ∈ Linf P := by
  obtain ⟨hXm, D, hD⟩ := hX
  refine ⟨?_, ⟨|c| + |D|, ?_⟩⟩
  · exact ((measurable_const.mul hBm)).add (hXm.mul (measurable_const.sub hBm))
  · filter_upwards [hD] with ω hω
    have hXle : |X ω| ≤ D := hω
    rcases hB01 ω with hb | hb
    · have h1 : bottomMix B c X ω = X ω := by simp [bottomMix, hb]
      rw [h1]
      have hD' : D ≤ |D| := le_abs_self D
      have hc' : (0:ℝ) ≤ |c| := abs_nonneg c
      linarith
    · have h1 : bottomMix B c X ω = c := by simp [bottomMix, hb]
      rw [h1]
      have hD' : (0:ℝ) ≤ |D| := abs_nonneg D
      linarith [le_abs_self c]

theorem isPTailOf_bottomMix {B X : Ω → ℝ} {C c p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hBm : Measurable B) (hB01 : ∀ ω, B ω = 0 ∨ B ω = 1)
    (hBp : P.real {ω | B ω = 1} = p) (hXm : Measurable X) (hind : IndepFun B X P)
    (hbound : ∀ᵐ ω ∂P, |X ω| ≤ C) (hc : c ≤ essInfRV P X) :
    IsPTailOf P p (bottomMix B c X) X :=
  isPTailOf_of_bottom_mass hp0 hp1 hBm hB01 hBp hXm hind hbound hc

/-! ## Theorem 1 (ii) from an independent `Bern(p)` variable -/

/-- The richness assumption the paper leaves implicit: for every pair of essentially bounded risks
there is a `Bern(p)` variable independent of the pair.  (On a rich atomless probability space this
is available; it is *not* a consequence of atomlessness alone.) -/
def HasIndepBernoulli (P : Measure Ω) (p : ℝ) : Prop :=
  ∀ X ∈ Linf P, ∀ Y ∈ Linf P, ∃ B : Ω → ℝ,
    IsBernoulli P p B ∧ IndepFun B (fun ω => (X ω, Y ω)) P

theorem indep_fst {B X Y : Ω → ℝ} (hind : IndepFun B (fun ω => (X ω, Y ω)) P) :
    IndepFun B X P :=
  hind.comp (φ := id) (ψ := Prod.fst) measurable_id measurable_fst

theorem indep_snd {B X Y : Ω → ℝ} (hind : IndepFun B (fun ω => (X ω, Y ω)) P) :
    IndepFun B Y P :=
  hind.comp (φ := id) (ψ := Prod.snd) measurable_id measurable_snd

theorem indep_sum {B X Y : Ω → ℝ} (hind : IndepFun B (fun ω => (X ω, Y ω)) P) :
    IndepFun B (fun ω => X ω + Y ω) P :=
  hind.comp (φ := id) (ψ := fun q : ℝ × ℝ => q.1 + q.2) measurable_id
    (measurable_fst.add measurable_snd)

theorem indep_convex {B X Y : Ω → ℝ} (lam : ℝ)
    (hind : IndepFun B (fun ω => (X ω, Y ω)) P) :
    IndepFun B (fun ω => lam * X ω + (1 - lam) * Y ω) P :=
  hind.comp (φ := id) (ψ := fun q : ℝ × ℝ => lam * q.1 + (1 - lam) * q.2) measurable_id
    ((measurable_fst.const_mul lam).add (measurable_snd.const_mul (1 - lam)))

/-- **Theorem 1 (ii) under the paper's (implicit) richness assumption.**  If for every pair of
essentially bounded risks the space carries a `Bern(p)` variable independent of the pair, then
subadditivity and convexity pass from `ρ` to `ρ*`; `≺cx`-monotonicity passes as well provided the
construction `X ↦ ess-inf(X)·B + X(1-B)` also preserves the convex order (the standard
convex-order transfer, which is not formalised here). -/
theorem theorem_1_ii_of_indep_bernoulli {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {rho rhoStar : (Ω → ℝ) → ℝ} (hpair : IsPTailPair P p rho rhoStar)
    (hrich : HasIndepBernoulli P p)
    (hcx : ∀ X ∈ Linf P, ∀ Y ∈ Linf P, CxOrder P X Y → ∃ (B : Ω → ℝ) (c : ℝ),
      IsBernoulli P p B ∧ IndepFun B (fun ω => (X ω, Y ω)) P ∧
        c ≤ essInfRV P X ∧ c ≤ essInfRV P Y ∧
        CxOrder P (bottomMix B c X) (bottomMix B c Y)) :
    (IsSubadditive P rho → IsSubadditive P rhoStar) ∧
    (IsConvexRM P rho → IsConvexRM P rhoStar) ∧
    (IsCxMonotone P rho → IsCxMonotone P rhoStar) := by
  have hkey : ∀ (B X : Ω → ℝ), IsBernoulli P p B → IndepFun B X P → X ∈ Linf P →
      IsPTailOf P p (bottomMix B (essInfRV P X) X) X := by
    intro B X hB hind hX
    obtain ⟨hBm, hB01, hBp⟩ := hB
    obtain ⟨hXm, C, hC⟩ := hX
    exact isPTailOf_bottomMix hp0 hp1 hBm hB01 hBp hXm hind hC (le_refl _)
  have hkeyc : ∀ (B X : Ω → ℝ) (c : ℝ), IsBernoulli P p B → IndepFun B X P → X ∈ Linf P →
      c ≤ essInfRV P X → IsPTailOf P p (bottomMix B c X) X := by
    intro B X c hB hind hX hc
    obtain ⟨hBm, hB01, hBp⟩ := hB
    obtain ⟨hXm, C, hC⟩ := hX
    exact isPTailOf_bottomMix hp0 hp1 hBm hB01 hBp hXm hind hC hc
  have hmem : ∀ (B : Ω → ℝ), (∀ ω, B ω = 0 ∨ B ω = 1) → Measurable B → ∀ (X : Ω → ℝ),
      X ∈ Linf P → bottomMix B (essInfRV P X) X ∈ Linf P := by
    intro B hB01 hBm X hX
    exact bottomMix_mem_Linf hBm hB01 hX
  have hreal : TailRealizable P p := by
    refine ⟨?_, ?_, ?_⟩
    · -- subadditivity
      intro X hX Y hY
      obtain ⟨hXm, C, hC⟩ := hX
      obtain ⟨hYm, D, hD⟩ := hY
      have hXmem : X ∈ Linf P := ⟨hXm, C, hC⟩
      have hYmem : Y ∈ Linf P := ⟨hYm, D, hD⟩
      obtain ⟨B, hB, hind⟩ := hrich X hXmem Y hYmem
      obtain ⟨hBm, hB01, hBp⟩ := hB
      refine ⟨bottomMix B (essInfRV P X) X, hmem B hB01 hBm X hXmem,
              bottomMix B (essInfRV P Y) Y, hmem B hB01 hBm Y hYmem,
              hkey B X ⟨hBm, hB01, hBp⟩ (indep_fst hind) hXmem,
              hkey B Y ⟨hBm, hB01, hBp⟩ (indep_snd hind) hYmem, ?_⟩
      have hsum : (fun ω => X ω + Y ω) ∈ Linf P := Linf_add hXmem hYmem
      have hpt : (fun ω => bottomMix B (essInfRV P X) X ω + bottomMix B (essInfRV P Y) Y ω)
          = bottomMix B (essInfRV P X + essInfRV P Y) (fun ω => X ω + Y ω) :=
        bottomMix_add B _ _ X Y
      rw [hpt]
      exact hkeyc B (fun ω => X ω + Y ω) _ ⟨hBm, hB01, hBp⟩ (indep_sum hind) hsum
        (essInfRV_add_le hXm hYm hC hD)
    · -- convexity
      intro X hX Y hY lam hl0 hl1
      obtain ⟨hXm, C, hC⟩ := hX
      obtain ⟨hYm, D, hD⟩ := hY
      have hXmem : X ∈ Linf P := ⟨hXm, C, hC⟩
      have hYmem : Y ∈ Linf P := ⟨hYm, D, hD⟩
      obtain ⟨B, hB, hind⟩ := hrich X hXmem Y hYmem
      obtain ⟨hBm, hB01, hBp⟩ := hB
      refine ⟨bottomMix B (essInfRV P X) X, hmem B hB01 hBm X hXmem,
              bottomMix B (essInfRV P Y) Y, hmem B hB01 hBm Y hYmem,
              hkey B X ⟨hBm, hB01, hBp⟩ (indep_fst hind) hXmem,
              hkey B Y ⟨hBm, hB01, hBp⟩ (indep_snd hind) hYmem, ?_⟩
      have hcomb : (fun ω => lam * X ω + (1 - lam) * Y ω) ∈ Linf P :=
        Linf_convex hXmem hYmem lam hl0 hl1
      have hpt : (fun ω => lam * bottomMix B (essInfRV P X) X ω
            + (1 - lam) * bottomMix B (essInfRV P Y) Y ω)
          = bottomMix B (lam * essInfRV P X + (1 - lam) * essInfRV P Y)
              (fun ω => lam * X ω + (1 - lam) * Y ω) :=
        bottomMix_convex B _ _ lam X Y
      rw [hpt]
      exact hkeyc B (fun ω => lam * X ω + (1 - lam) * Y ω) _ ⟨hBm, hB01, hBp⟩
        (indep_convex lam hind) hcomb (essInfRV_convex_le hXm hYm hC hD hl0 hl1)
    · -- convex-order monotonicity: a *common* bottom level `c` is needed, since a `≺cx`-smaller
      -- risk may have a strictly larger essential infimum
      intro X hX Y hY hXY
      obtain ⟨B, c, hB, hind, hcX, hcY, hord⟩ := hcx X hX Y hY hXY
      obtain ⟨hBm, hB01, hBp⟩ := hB
      exact ⟨bottomMix B c X, bottomMix_mem_Linf hBm hB01 hX,
             bottomMix B c Y, bottomMix_mem_Linf hBm hB01 hY,
             hkeyc B X c ⟨hBm, hB01, hBp⟩ (indep_fst hind) hX hcX,
             hkeyc B Y c ⟨hBm, hB01, hBp⟩ (indep_snd hind) hY hcY, hord⟩
  exact theorem_1_ii_of_tailRealizable hpair hreal

/-! ## Gated convex kernel (the new lemma of this round) -/

set_option maxHeartbeats 800000 in
/-- **Convex tail-representative kernel under an independent Bernoulli variable.**
Given `B01 ~ Bern(p)` independent of the bounded pair `(X, Y)`, the bottom-mass mixtures
`LX = bottomMix B01 (essInf X) X`, `LY = bottomMix B01 (essInf Y) Y` are `p`-tail
representatives of `X` and `Y` (Eq. (14), platform order `IsPTailOf P p LX X`); moreover
`lam • LX + (1 - lam) • LY = bottomMix B01 (lam * essInf X + (1 - lam) * essInf Y)
(lam • X + (1 - lam) • Y)` pointwise (`bottomMix_convex`), and since
`lam * essInf X + (1 - lam) * essInf Y ≤ essInf (lam • X + (1 - lam) • Y)`
(`essInfRV_convex_le`), that combination is a `p`-tail representative of the combination.
Convexity of `rho` applied to the pointwise combination gives the kernel inequality. -/
theorem convex_kernel_gated_proof {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hconv : IsConvexRM P rho)
    (X Y : Ω → ℝ) (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hBern : ∃ B01 : Ω → ℝ, IsBernoulli P p B01 ∧ IndepFun B01 (fun ω => (X ω, Y ω)) P) :
    ∃ (LX LY LC : Ω → ℝ), LX ∈ Linf P ∧ LY ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LX X ∧ IsPTailOf P p LY Y ∧
      IsPTailOf P p LC (fun ω => lam * X ω + (1 - lam) * Y ω) ∧
      rho LC ≤ lam * rho LX + (1 - lam) * rho LY := by
  obtain ⟨B01, hB01bern, hind⟩ := hBern
  obtain ⟨hB01m, hB01, hB01p⟩ := hB01bern
  obtain ⟨hXm, CX, hCX⟩ := hX
  obtain ⟨hYm, CY, hCY⟩ := hY
  have hindX : IndepFun B01 X P :=
    hind.comp (φ := id) (ψ := Prod.fst) measurable_id measurable_fst
  have hindY : IndepFun B01 Y P :=
    hind.comp (φ := id) (ψ := Prod.snd) measurable_id measurable_snd
  have hindC : IndepFun B01 (fun ω => lam * X ω + (1 - lam) * Y ω) P :=
    indep_convex lam hind
  have hXmem : X ∈ Linf P := ⟨hXm, CX, hCX⟩
  have hYmem : Y ∈ Linf P := ⟨hYm, CY, hCY⟩
  have hcBound : ∀ᵐ ω ∂P, |(fun ω => lam * X ω + (1 - lam) * Y ω) ω| ≤ lam * CX + (1 - lam) * CY := by
    have h1 : (0 : ℝ) ≤ 1 - lam := by linarith
    filter_upwards [hCX, hCY] with ω hωX hωY
    calc |lam * X ω + (1 - lam) * Y ω|
        ≤ |lam * X ω| + |(1 - lam) * Y ω| := abs_add_le _ _
      _ = lam * |X ω| + (1 - lam) * |Y ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg h1]
      _ ≤ lam * CX + (1 - lam) * CY := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hωX hl0
          · exact mul_le_mul_of_nonneg_left hωY h1
  refine ⟨bottomMix B01 (essInfRV P X) X, bottomMix B01 (essInfRV P Y) Y,
    bottomMix B01 (lam * essInfRV P X + (1 - lam) * essInfRV P Y)
      (fun ω => lam * X ω + (1 - lam) * Y ω),
    bottomMix_mem_Linf hB01m hB01 hXmem, bottomMix_mem_Linf hB01m hB01 hYmem,
    bottomMix_mem_Linf hB01m hB01 (Linf_convex hXmem hYmem lam hl0 hl1),
    isPTailOf_bottomMix hp0 hp1 hB01m hB01 hB01p hXm hindX hCX (le_refl _),
    isPTailOf_bottomMix hp0 hp1 hB01m hB01 hB01p hYm hindY hCY (le_refl _),
    isPTailOf_bottomMix hp0 hp1 hB01m hB01 hB01p
      ((hXm.const_mul lam).add (hYm.const_mul (1 - lam))) hindC hcBound
      (essInfRV_convex_le hXm hYm hCX hCY hl0 hl1), ?_⟩
  have hcomb_eq : (fun ω => lam * bottomMix B01 (essInfRV P X) X ω
        + (1 - lam) * bottomMix B01 (essInfRV P Y) Y ω)
      = bottomMix B01 (lam * essInfRV P X + (1 - lam) * essInfRV P Y)
          (fun ω => lam * X ω + (1 - lam) * Y ω) :=
    bottomMix_convex B01 (essInfRV P X) (essInfRV P Y) lam X Y
  rw [← hcomb_eq]
  exact hconv _ (bottomMix_mem_Linf hB01m hB01 hXmem) _
    (bottomMix_mem_Linf hB01m hB01 hYmem) lam hl0 hl1

end TailRiskTheory.Generator


open MeasureTheory ProbabilityTheory
open TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

/-- **Convex tail-representative kernel under an independent Bernoulli variable.** -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hconv : IsConvexRM P rho)
    (X Y : Ω → ℝ) (hX : X ∈ Linf P) (hY : Y ∈ Linf P) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hBern : ∃ B01 : Ω → ℝ, IsBernoulli P p B01 ∧ IndepFun B01 (fun ω => (X ω, Y ω)) P) :
    ∃ (LX LY LC : Ω → ℝ), LX ∈ Linf P ∧ LY ∈ Linf P ∧ LC ∈ Linf P ∧
      IsPTailOf P p LX X ∧ IsPTailOf P p LY Y ∧
      IsPTailOf P p LC (fun ω => lam * X ω + (1 - lam) * Y ω) ∧
      rho LC ≤ lam * rho LX + (1 - lam) * rho LY :=
  @TailRiskTheory.Generator.convex_kernel_gated_proof Ω _ P _ p hp0 hp1 rho hconv X Y hX hY lam hl0 hl1 hBern

#print axioms solution
