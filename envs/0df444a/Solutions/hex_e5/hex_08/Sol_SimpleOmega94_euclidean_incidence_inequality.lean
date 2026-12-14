-- Prove2me | solution 1 for SimpleOmega94.euclidean_incidence_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:05:41.571248+00:00
-- url     : https://prove2.me/submissions/c63a7610-9029-4ac3-a398-05d6fa970b1d

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_17.hex_b2.Thm_SimpleOmega94_lambda_dim_growth
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_5b.hex_6a.Thm_SimpleOmega94_squared_midpoint_consequences
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false

noncomputable section

open Filter Topology BigOperators PiTensorProduct TensorProduct
open scoped Classical

namespace SimpleOmega94.EuclideanIncidence

/-! ## Section 1: Directional pairing and `dirClusterNorm` properties -/

private lemma dirPairing_self_left {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    (o y : X) : dirPairing o o y = 0 := by
  have h3 := squared_midpoint_consequences.2.2.1 X o o y
  have hlo : 0 ≤ dirPairing o o y := by
    have := h3.2.2.2.1
    simpa [dist_self] using this
  have hhi : dirPairing o o y ≤ 0 := by
    have := h3.2.2.2.2.1
    simpa [dist_self] using this
  exact le_antisymm hhi hlo

private lemma dirClusterNorm_nonneg {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {ι : Type} (o : X) (x : ι → X) (C : Finset ι) :
    0 ≤ dirClusterNorm o x C := by
  unfold dirClusterNorm
  apply Real.sSup_nonneg
  rintro r ⟨y, hy, rfl⟩
  exact div_nonneg (le_max_left _ _) dist_nonneg

private lemma dirClusterNorm_bddAbove {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {ι : Type} (o : X) (x : ι → X) (C : Finset ι) :
    BddAbove { r : ℝ | ∃ y : X, y ≠ o ∧
      r = max 0 (∑ i ∈ C, dirPairing o (x i) y) / dist o y } := by
  refine ⟨∑ i ∈ C, dist o (x i), ?_⟩
  rintro r ⟨y, hy, rfl⟩
  have hdy : 0 < dist o y := dist_pos.mpr hy.symm
  rw [div_le_iff₀ hdy]
  have hsum_nn : 0 ≤ (∑ i ∈ C, dist o (x i)) * dist o y :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_of_lt hdy)
  refine max_le hsum_nn ?_
  calc ∑ i ∈ C, dirPairing o (x i) y
      ≤ ∑ i ∈ C, dist o (x i) * dist o y :=
        Finset.sum_le_sum fun i _ => (squared_midpoint_consequences.2.2.1 X o (x i) y).2.2.2.2.1
    _ = (∑ i ∈ C, dist o (x i)) * dist o y := (Finset.sum_mul _ _ _).symm

private lemma dirClusterNorm_le_of_forall {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {ι : Type} (o : X) (x : ι → X) (C : Finset ι) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y : X, y ≠ o → ∑ i ∈ C, dirPairing o (x i) y ≤ B * dist o y) :
    dirClusterNorm o x C ≤ B := by
  unfold dirClusterNorm
  apply Real.sSup_le _ hB
  rintro r ⟨y, hy, rfl⟩
  have hdy : 0 < dist o y := dist_pos.mpr hy.symm
  rw [div_le_iff₀ hdy]
  exact max_le (mul_nonneg hB (le_of_lt hdy)) (h y hy)

private lemma dirClusterNorm_singleton {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {ι : Type} (o : X) (x : ι → X) (i : ι) :
    dirClusterNorm o x {i} = dist o (x i) := by
  apply le_antisymm
  · refine dirClusterNorm_le_of_forall o x {i} dist_nonneg fun y _ => ?_
    simpa using (squared_midpoint_consequences.2.2.1 X o (x i) y).2.2.2.2.1
  · by_cases hx : x i = o
    · rw [hx, dist_self]
      exact dirClusterNorm_nonneg o x {i}
    · have hdx : 0 < dist o (x i) := dist_pos.mpr (Ne.symm hx)
      have hdiag : dirPairing o (x i) (x i) = dist o (x i) ^ 2 :=
        (squared_midpoint_consequences.2.2.1 X o (x i) (x i)).2.2.2.2.2.1
      have hmem : dist o (x i) ∈ { r : ℝ | ∃ y : X, y ≠ o ∧
          r = max 0 (∑ j ∈ ({i} : Finset ι), dirPairing o (x j) y) / dist o y } := by
        refine ⟨x i, hx, ?_⟩
        rw [Finset.sum_singleton, hdiag, max_eq_right (sq_nonneg _), sq,
          mul_div_cancel_right₀ _ (ne_of_gt hdx)]
      exact le_csSup (dirClusterNorm_bddAbove o x {i}) hmem

private lemma dirClusterNorm_image_injective {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {α β : Type} [DecidableEq β] (o : X) (x : β → X) {f : α → β} (hf : Function.Injective f) (C : Finset α) :
    dirClusterNorm o x (C.image f) = dirClusterNorm o (x ∘ f) C := by
  unfold dirClusterNorm
  congr 1; ext r
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, hy, ?_⟩
  · rw [Finset.sum_image (fun a _ b _ hab => hf hab)]; rfl
  · rw [Finset.sum_image (fun a _ b _ hab => hf hab)]; rfl

private lemma tendsto_radial_diff_quot {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    (o p y : X) :
    Tendsto (fun ρ : ℝ => dist o p * (dist o p - dist p (SquaredMidpointSpace.seg o y ρ)) / ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (dirPairing o p y)) := by
  by_cases hp : dist o p = 0
  · have hpo : p = o := (dist_eq_zero.mp hp).symm
    subst hpo
    rw [dirPairing_self_left]
    simp only [dist_self, zero_mul, zero_div]
    exact tendsto_const_nhds
  · have hr_pos : 0 < dist o p := lt_of_le_of_ne dist_nonneg (Ne.symm hp)
    have hq := (squared_midpoint_consequences.2.2.1 X o p y).2.2.1
    have hd_tendsto : Tendsto (fun ρ : ℝ => dist p (SquaredMidpointSpace.seg o y ρ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (dist o p)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hIoo : Set.Ioo (0 : ℝ) (min 1 (ε / (dist o y + 1))) ∈ nhdsWithin 0 (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hε (by linarith [dist_nonneg (x := o) (y := y)])))
      filter_upwards [hIoo] with ρ hρ
      rw [Real.dist_eq]
      have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
      have hρ1 : ρ ≤ 1 := le_trans (le_of_lt hρ.2) (min_le_left _ _)
      have hρe : ρ < ε / (dist o y + 1) := lt_of_lt_of_le hρ.2 (min_le_right _ _)
      have hseg : dist o (SquaredMidpointSpace.seg o y ρ) = ρ * dist o y :=
        SquaredMidpointSpace.seg_dist_left o y ρ hρ0 hρ1
      have habs : |dist p (SquaredMidpointSpace.seg o y ρ) - dist o p| ≤
          dist o (SquaredMidpointSpace.seg o y ρ) := by
        rw [abs_sub_le_iff]
        constructor
        · have := dist_triangle p o (SquaredMidpointSpace.seg o y ρ)
          rw [dist_comm p o] at this; linarith
        · have := dist_triangle p (SquaredMidpointSpace.seg o y ρ) o
          rw [dist_comm p o, dist_comm (SquaredMidpointSpace.seg o y ρ) o] at this; linarith
      have hdy_pos : 0 < dist o y + 1 := by linarith [dist_nonneg (x := o) (y := y)]
      have hmul : ρ * dist o y < ε := by
        have h1 : ρ * (dist o y + 1) < ε := (lt_div_iff₀ hdy_pos).mp hρe
        nlinarith [hρ.1]
      linarith
    have hfac : Tendsto (fun ρ : ℝ => (2 * dist o p) / (dist o p + dist p (SquaredMidpointSpace.seg o y ρ)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have h1 : Tendsto (fun ρ : ℝ => (2 * dist o p) / (dist o p + dist p (SquaredMidpointSpace.seg o y ρ)))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((2 * dist o p) / (dist o p + dist o p))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hd_tendsto) (by linarith)
      rwa [show dist o p + dist o p = 2 * dist o p by ring, div_self (by linarith)] at h1
    have hrem : Tendsto (fun ρ : ℝ => (ρ / 2) * dist o y ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hid : Tendsto (fun ρ : ℝ => ρ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (hid.div_const 2).mul_const (dist o y ^ 2)
    have hprod : Tendsto (fun ρ : ℝ =>
        (2 * dist o p) / (dist o p + dist p (SquaredMidpointSpace.seg o y ρ)) *
        ((dist o p ^ 2 + ρ ^ 2 * dist o y ^ 2 -
            dist p (SquaredMidpointSpace.seg o y ρ) ^ 2) / (2 * ρ) -
          (ρ / 2) * dist o y ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (dirPairing o p y)) := by
      simpa using hfac.mul (hq.sub hrem)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hden : dist o p + dist p (SquaredMidpointSpace.seg o y ρ) ≠ 0 := by
      linarith [dist_nonneg (x := p) (y := SquaredMidpointSpace.seg o y ρ)]
    have hρne : ρ ≠ 0 := ne_of_gt hρ
    field_simp [hden, hρne]
    ring

/-! ## Section 2: Collinear geometry and fibre-partition combinatorics -/

private def collinear {K : Type} [Field K] (a b c : K × K) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)

private def secants {K : Type} [Field K] (S : Finset (K × K)) : Finset (Finset (K × K)) :=
  ((S.product S).filter (fun p => p.1 ≠ p.2)).image
    (fun p => S.filter (fun c => collinear p.1 p.2 c))

private def projDir {K : Type} [Field K] (α : Option K) (p : K × K) : K :=
  match α with
  | none => p.1
  | some a => p.1 * a + p.2

private def finSlopes {K : Type} [Field K] (S : Finset (K × K)) : Finset K :=
  ((S.product S).filter (fun p => p.1.1 ≠ p.2.1)).image
    (fun p => -(p.2.2 - p.1.2) / (p.2.1 - p.1.1))

private def allDirs {K : Type} [Field K] (S : Finset (K × K)) : Finset (Option K) :=
  insert none ((finSlopes S).image some)

private def fibreOf {K : Type} [Field K] (S : Finset (K × K)) (α : Option K)
    (p : K × K) : Finset (K × K) :=
  S.filter (fun q => projDir α q = projDir α p)

private def fibres {K : Type} [Field K] (S : Finset (K × K)) (α : Option K) :
    Finset (Finset (K × K)) :=
  S.image (fibreOf S α)

private lemma allDirs_card {K : Type} [Field K] (S : Finset (K × K)) :
    (allDirs S).card = (finSlopes S).card + 1 := by
  unfold allDirs
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective K)]

private lemma collinear_iff_proj_none {K : Type} [Field K] {a b c : K × K}
    (hne : a ≠ b) (h1 : a.1 = b.1) :
    collinear a b c ↔ projDir none c = projDir none a := by
  unfold collinear projDir
  dsimp only
  have h2 : b.2 - a.2 ≠ 0 := by
    intro h
    apply hne
    exact Prod.ext h1 (sub_eq_zero.mp h).symm
  rw [← h1, sub_self, zero_mul]
  constructor
  · intro h
    have h0 : c.1 - a.1 = 0 := (mul_eq_zero.mp h.symm).resolve_right h2
    exact sub_eq_zero.mp h0
  · intro h
    rw [h, sub_self, zero_mul]

private lemma collinear_iff_proj_some {K : Type} [Field K] {a b c : K × K}
    (h1 : a.1 ≠ b.1) :
    collinear a b c ↔
      projDir (some (-(b.2 - a.2) / (b.1 - a.1))) c =
        projDir (some (-(b.2 - a.2) / (b.1 - a.1))) a := by
  unfold collinear projDir
  dsimp only
  have h1' : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have eq1 : (c.1 * (-(b.2 - a.2) / (b.1 - a.1)) + c.2) * (b.1 - a.1) =
      -(c.1 * (b.2 - a.2)) + c.2 * (b.1 - a.1) := by
    field_simp [h1']
  have eq2 : (a.1 * (-(b.2 - a.2) / (b.1 - a.1)) + a.2) * (b.1 - a.1) =
      -(a.1 * (b.2 - a.2)) + a.2 * (b.1 - a.1) := by
    field_simp [h1']
  constructor
  · intro h
    apply mul_right_cancel₀ h1'
    rw [eq1, eq2]
    linear_combination h
  · intro h
    have hm := congrArg (· * (b.1 - a.1)) h
    rw [eq1, eq2] at hm
    linear_combination hm

private lemma projDir_eq_unique_dir {K : Type} [Field K] {a b : K × K} {α₁ α₂ : Option K}
    (hne : a ≠ b) (h1 : projDir α₁ a = projDir α₁ b) (h2 : projDir α₂ a = projDir α₂ b) :
    α₁ = α₂ := by
  cases α₁ with
  | none =>
    cases α₂ with
    | none => rfl
    | some s₂ =>
      simp only [projDir] at h1 h2
      have h2' : a.2 = b.2 := by
        rw [h1] at h2; exact add_left_cancel h2
      exact absurd (Prod.ext h1 h2') hne
  | some s₁ =>
    cases α₂ with
    | none =>
      simp only [projDir] at h1 h2
      have h1' : a.2 = b.2 := by
        rw [h2] at h1; exact add_left_cancel h1
      exact absurd (Prod.ext h2 h1') hne
    | some s₂ =>
      simp only [projDir] at h1 h2
      have ha1 : a.1 - b.1 ≠ 0 := by
        intro h
        have ha1' : a.1 = b.1 := sub_eq_zero.mp h
        have ha2' : a.2 = b.2 := by rw [ha1'] at h1; exact add_left_cancel h1
        exact hne (Prod.ext ha1' ha2')
      have hs : (a.1 - b.1) * (s₁ - s₂) = 0 := by linear_combination h1 - h2
      have hs0 : s₁ - s₂ = 0 := (mul_eq_zero.mp hs).resolve_left ha1
      exact congrArg some (sub_eq_zero.mp hs0)

private lemma mem_secants_iff_exists_nonSing {K : Type} [Field K] (S : Finset (K × K))
    (L : Finset (K × K)) :
    L ∈ secants S ↔ ∃ α ∈ allDirs S, L ∈ (fibres S α).filter (fun C => 2 ≤ C.card) := by
  constructor
  · intro hL
    rcases Finset.mem_image.mp hL with ⟨⟨a, b⟩, hab, rfl⟩
    have hab1 := Finset.mem_filter.mp hab
    have hab2 := Finset.mem_product.mp hab1.1
    obtain ⟨ha, hb⟩ := hab2
    have hne : a ≠ b := hab1.2
    by_cases h1 : a.1 = b.1
    · refine ⟨none, Finset.mem_insert_self _ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
        ext c; simp only [fibreOf, Finset.mem_filter, collinear_iff_proj_none hne h1]
      · have hsub : ({a, b} : Finset (K × K)) ⊆ S.filter (fun c => collinear a b c) := by
          intro c hc
          rw [Finset.mem_insert, Finset.mem_singleton] at hc
          rw [Finset.mem_filter, collinear_iff_proj_none hne h1]
          rcases hc with rfl | rfl
          · exact ⟨ha, rfl⟩
          · exact ⟨hb, h1.symm⟩
        calc 2 = ({a, b} : Finset (K × K)).card := (Finset.card_pair hne).symm
          _ ≤ (S.filter (fun c => collinear a b c)).card := Finset.card_le_card hsub
    · set s := -(b.2 - a.2) / (b.1 - a.1)
      have hs : s ∈ finSlopes S := by
        refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, h1⟩
      refine ⟨some s, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hs),
        Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
        ext c; simp only [fibreOf, Finset.mem_filter, s, collinear_iff_proj_some h1]
      · have hsub : ({a, b} : Finset (K × K)) ⊆ S.filter (fun c => collinear a b c) := by
          intro c hc
          rw [Finset.mem_insert, Finset.mem_singleton] at hc
          rw [Finset.mem_filter]
          rcases hc with rfl | rfl
          · exact ⟨ha, by unfold collinear; ring⟩
          · exact ⟨hb, by unfold collinear; ring⟩
        calc 2 = ({a, b} : Finset (K × K)).card := (Finset.card_pair hne).symm
          _ ≤ (S.filter (fun c => collinear a b c)).card := Finset.card_le_card hsub
  · rintro ⟨α, _, hL⟩
    rw [Finset.mem_filter] at hL
    obtain ⟨hL_fib, hL_card⟩ := hL
    rcases Finset.mem_image.mp hL_fib with ⟨p, _, rfl⟩
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (fibreOf S α p).card)
    rw [fibreOf, Finset.mem_filter] at ha hb
    refine Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha.1, hb.1⟩, hne⟩, ?_⟩
    cases α with
    | none =>
      have h1 : a.1 = b.1 := ha.2.trans hb.2.symm
      ext c
      simp only [fibreOf, Finset.mem_filter]
      rw [collinear_iff_proj_none hne h1]
      simp only [projDir] at ha ⊢
      constructor
      · intro ⟨hc, hca⟩; exact ⟨hc, hca.trans ha.2⟩
      · intro ⟨hc, hcp⟩; exact ⟨hc, hcp.trans ha.2.symm⟩
    | some s =>
      have hab_eq : a.1 * s + a.2 = b.1 * s + b.2 := ha.2.trans hb.2.symm
      have h1 : a.1 ≠ b.1 := by
        intro h1
        have h2 : a.2 = b.2 := by rw [h1] at hab_eq; exact add_left_cancel hab_eq
        exact hne (Prod.ext h1 h2)
      have hs_eq : s = -(b.2 - a.2) / (b.1 - a.1) := by
        have h1' : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
        apply mul_right_cancel₀ h1'
        rw [div_mul_cancel₀ _ h1']
        linear_combination -hab_eq
      ext c
      simp only [fibreOf, Finset.mem_filter, collinear_iff_proj_some h1, ← hs_eq]
      constructor
      · intro ⟨hc, hca⟩; exact ⟨hc, hca.trans ha.2⟩
      · intro ⟨hc, hcp⟩; exact ⟨hc, hcp.trans ha.2.symm⟩

private lemma nonSing_unique_dir {K : Type} [Field K] (S : Finset (K × K))
    {α₁ α₂ : Option K} {C : Finset (K × K)}
    (h1 : C ∈ (fibres S α₁).filter (fun L => 2 ≤ L.card))
    (h2 : C ∈ (fibres S α₂).filter (fun L => 2 ≤ L.card)) :
    α₁ = α₂ := by
  rw [Finset.mem_filter] at h1 h2
  obtain ⟨h1f, hcard⟩ := h1
  obtain ⟨h2f, _⟩ := h2
  rcases Finset.mem_image.mp h1f with ⟨p₁, _, hp₁⟩
  rcases Finset.mem_image.mp h2f with ⟨p₂, _, hp₂⟩
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have ha1 : projDir α₁ a = projDir α₁ p₁ := by
    rw [← hp₁, fibreOf, Finset.mem_filter] at ha; exact ha.2
  have hb1 : projDir α₁ b = projDir α₁ p₁ := by
    rw [← hp₁, fibreOf, Finset.mem_filter] at hb; exact hb.2
  have ha2 : projDir α₂ a = projDir α₂ p₂ := by
    rw [← hp₂, fibreOf, Finset.mem_filter] at ha; exact ha.2
  have hb2 : projDir α₂ b = projDir α₂ p₂ := by
    rw [← hp₂, fibreOf, Finset.mem_filter] at hb; exact hb.2
  exact projDir_eq_unique_dir hne (ha1.trans hb1.symm) (ha2.trans hb2.symm)

private lemma sum_nonSing_eq_sum_secants {K : Type} [Field K] (S : Finset (K × K))
    (f : Finset (K × K) → ℝ) :
    ∑ α ∈ allDirs S, ∑ C ∈ (fibres S α).filter (fun L => 2 ≤ L.card), f C =
      ∑ L ∈ secants S, f L := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext L
    simp only [Finset.mem_biUnion, mem_secants_iff_exists_nonSing]
  · intro α₁ _ α₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    exact hne (nonSing_unique_dir S hC1 hC2)

private lemma fibre_eq_of_mem {K : Type} [Field K] {S : Finset (K × K)} {α : Option K}
    {L : Finset (K × K)} {p : K × K} (hL : L ∈ fibres S α) (hp : p ∈ L) :
    L = fibreOf S α p := by
  rcases Finset.mem_image.mp hL with ⟨q, _, rfl⟩
  have hpq : projDir α p = projDir α q := (Finset.mem_filter.mp hp).2
  ext c; simp only [fibreOf, Finset.mem_filter, hpq]

private lemma secants_through_card_eq {K : Type} [Field K] (S : Finset (K × K))
    {p : K × K} (hp : p ∈ S) :
    ((secants S).filter (fun L => p ∈ L)).card =
      ((allDirs S).filter (fun α => 2 ≤ (fibreOf S α p).card)).card := by
  refine Finset.card_bij (fun L hL => Classical.choose
      ((mem_secants_iff_exists_nonSing S L).mp (Finset.mem_filter.mp hL).1)) ?_ ?_ ?_
  · intro L hL
    have hL' := Finset.mem_filter.mp hL
    have hspec := Classical.choose_spec ((mem_secants_iff_exists_nonSing S L).mp hL'.1)
    have hL_eq := fibre_eq_of_mem (Finset.mem_filter.mp hspec.2).1 hL'.2
    refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
    rw [← hL_eq]
    exact (Finset.mem_filter.mp hspec.2).2
  · intro L₁ hL₁ L₂ hL₂ heq
    have h1 := Finset.mem_filter.mp hL₁
    have h2 := Finset.mem_filter.mp hL₂
    have hs1 := Classical.choose_spec ((mem_secants_iff_exists_nonSing S L₁).mp h1.1)
    have hs2 := Classical.choose_spec ((mem_secants_iff_exists_nonSing S L₂).mp h2.1)
    have hEq1 := fibre_eq_of_mem (Finset.mem_filter.mp hs1.2).1 h1.2
    have hEq2 := fibre_eq_of_mem (Finset.mem_filter.mp hs2.2).1 h2.2
    rw [hEq1, hEq2, heq]
  · intro α hα
    rw [Finset.mem_filter] at hα
    have hfib_mem : fibreOf S α p ∈ (fibres S α).filter (fun C => 2 ≤ C.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hα.2⟩
    have hsec : fibreOf S α p ∈ secants S :=
      (mem_secants_iff_exists_nonSing S _).mpr ⟨α, hα.1, hfib_mem⟩
    have hp_in : p ∈ fibreOf S α p := Finset.mem_filter.mpr ⟨hp, rfl⟩
    refine ⟨fibreOf S α p, Finset.mem_filter.mpr ⟨hsec, hp_in⟩, ?_⟩
    have hspec := Classical.choose_spec ((mem_secants_iff_exists_nonSing S (fibreOf S α p)).mp hsec)
    exact nonSing_unique_dir S hspec.2 hfib_mem

private lemma secants_through_card_ge_one {K : Type} [Field K] {S : Finset (K × K)}
    (hS : 2 ≤ S.card) {p : K × K} (hp : p ∈ S) :
    1 ≤ ((secants S).filter (fun L => p ∈ L)).card := by
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hex : ∃ q ∈ S, q ≠ p := by
    by_cases hap : a = p
    · exact ⟨b, hb, fun h => hne (hap.trans h.symm)⟩
    · exact ⟨a, ha, hap⟩
  obtain ⟨q, hq, hqp⟩ := hex
  refine Finset.card_pos.mpr ⟨S.filter (fun c => collinear p q c), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨(p, q),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hqp.symm⟩, rfl⟩
  · exact Finset.mem_filter.mpr ⟨hp, by unfold collinear; ring⟩

private lemma sum_sing_fibres_eq {K : Type} [Field K] (S : Finset (K × K))
    (f : Finset (K × K) → ℝ) :
    ∑ α ∈ allDirs S, ∑ C ∈ (fibres S α).filter (fun L => L.card = 1), f C =
      ∑ p ∈ S,
        ((((allDirs S).card - ((secants S).filter (fun L => p ∈ L)).card : ℕ) : ℝ) * f {p}) := by
  have hinner : ∀ α ∈ allDirs S,
      ∑ C ∈ (fibres S α).filter (fun L => L.card = 1), f C =
        ∑ p ∈ S.filter (fun p => (fibreOf S α p).card = 1), f {p} := by
    intro α _
    have himg : (fibres S α).filter (fun L => L.card = 1) =
        (S.filter (fun p => (fibreOf S α p).card = 1)).image (fun p => ({p} : Finset (K × K))) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_image, fibres]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hcard⟩
        have hp_mem : p ∈ fibreOf S α p := Finset.mem_filter.mpr ⟨hp, rfl⟩
        have hsing : fibreOf S α p = {p} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
          rw [hq] at hp_mem ⊢
          rw [Finset.mem_singleton.mp hp_mem]
        exact ⟨p, ⟨hp, hcard⟩, hsing.symm⟩
      · rintro ⟨p, ⟨hp, hcard⟩, rfl⟩
        have hp_mem : p ∈ fibreOf S α p := Finset.mem_filter.mpr ⟨hp, rfl⟩
        have hsing : fibreOf S α p = {p} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
          rw [hq] at hp_mem ⊢
          rw [Finset.mem_singleton.mp hp_mem]
        exact ⟨⟨p, hp, hsing⟩, Finset.card_singleton p⟩
    rw [himg, Finset.sum_image]
    intro a _ b _ hab
    exact Finset.singleton_injective hab
  rw [Finset.sum_congr rfl hinner]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hpart : ((allDirs S).filter (fun α => (fibreOf S α p).card = 1)).card +
      ((allDirs S).filter (fun α => 2 ≤ (fibreOf S α p).card)).card = (allDirs S).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext α
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hpos : 1 ≤ (fibreOf S α p).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        by_cases hc : (fibreOf S α p).card = 1
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, by omega⟩
    · rw [Finset.disjoint_left]
      intro α h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
  rw [secants_through_card_eq S hp]
  omega

private lemma reduction_to_fibre_sum {K : Type} [Field K]
    {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {S : Finset (K × K)} (hS : 2 ≤ S.card) (x : K × K → X) (o : X)
    (hfib : ∑ α ∈ allDirs S, ∑ C ∈ fibres S α, dirClusterNorm o x C ^ 2 ≤
      (((allDirs S).card - 1 : ℕ) : ℝ) * ∑ p ∈ S, dist o (x p) ^ 2) :
    ∑ L ∈ secants S, dirClusterNorm o x L ^ 2 ≤
      ∑ i ∈ S, ((((secants S).filter (fun L => i ∈ L)).card - 1 : ℕ) : ℝ) *
        dist o (x i) ^ 2 := by
  have hsplit : ∀ α ∈ allDirs S,
      ∑ C ∈ fibres S α, dirClusterNorm o x C ^ 2 =
        (∑ C ∈ (fibres S α).filter (fun L => 2 ≤ L.card), dirClusterNorm o x C ^ 2) +
        (∑ C ∈ (fibres S α).filter (fun L => L.card = 1), dirClusterNorm o x C ^ 2) := by
    intro α _
    rw [← Finset.sum_union]
    · congr 1; ext C
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hC
        rcases Finset.mem_image.mp hC with ⟨p, hp, rfl⟩
        have hpos : 1 ≤ (fibreOf S α p).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        by_cases hc : (fibreOf S α p).card = 1
        · exact Or.inr ⟨hC, hc⟩
        · exact Or.inl ⟨hC, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]
      intro C h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    sum_nonSing_eq_sum_secants, sum_sing_fibres_eq] at hfib
  have hsing_val : ∀ p ∈ S,
      ((((allDirs S).card - ((secants S).filter (fun L => p ∈ L)).card : ℕ) : ℝ) *
        dirClusterNorm o x {p} ^ 2) =
      ((((allDirs S).card - ((secants S).filter (fun L => p ∈ L)).card : ℕ) : ℝ) *
        dist o (x p) ^ 2) := by
    intro p _; rw [dirClusterNorm_singleton]
  rw [Finset.sum_congr rfl hsing_val, Finset.mul_sum] at hfib
  have hcoeff : ∀ p ∈ S,
      (((allDirs S).card - 1 : ℕ) : ℝ) * dist o (x p) ^ 2 -
        ((((allDirs S).card - ((secants S).filter (fun L => p ∈ L)).card : ℕ) : ℝ) *
          dist o (x p) ^ 2) =
      ((((secants S).filter (fun L => p ∈ L)).card - 1 : ℕ) : ℝ) * dist o (x p) ^ 2 := by
    intro p hp
    have ht1 : 1 ≤ ((secants S).filter (fun L => p ∈ L)).card :=
      secants_through_card_ge_one hS hp
    have htle : ((secants S).filter (fun L => p ∈ L)).card ≤ (allDirs S).card := by
      rw [secants_through_card_eq S hp]
      exact Finset.card_filter_le _ _
    have hD1 : 1 ≤ (allDirs S).card := by rw [allDirs_card]; omega
    rw [Nat.cast_sub hD1, Nat.cast_sub htle, Nat.cast_sub ht1]
    ring
  calc ∑ L ∈ secants S, dirClusterNorm o x L ^ 2
      ≤ (∑ p ∈ S, (((allDirs S).card - 1 : ℕ) : ℝ) * dist o (x p) ^ 2) -
          (∑ p ∈ S, ((((allDirs S).card - ((secants S).filter (fun L => p ∈ L)).card : ℕ) : ℝ) *
            dist o (x p) ^ 2)) := by linarith
    _ = ∑ p ∈ S, ((((allDirs S).card - 1 : ℕ) : ℝ) * dist o (x p) ^ 2 -
          ((((allDirs S).card - ((secants S).filter (fun L => p ∈ L)).card : ℕ) : ℝ) *
            dist o (x p) ^ 2)) := (Finset.sum_sub_distrib _ _).symm
    _ = ∑ p ∈ S, ((((secants S).filter (fun L => p ∈ L)).card - 1 : ℕ) : ℝ) *
          dist o (x p) ^ 2 := Finset.sum_congr rfl hcoeff

/-! ## Section 3: Pfaffian parity, homogeneity, `RatFunc K` regularity, and evaluation -/

private def listWeight {k : ℕ} (l : List (Fin k × ℕ)) : ℕ :=
  (l.map (fun v => 2 * v.2 + 1)).sum

private lemma listWeight_mod_two {k : ℕ} (l : List (Fin k × ℕ)) :
    listWeight l % 2 = l.length % 2 := by
  induction l with
  | nil => simp [listWeight]
  | cons a t ih =>
    simp only [listWeight, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private lemma listWeight_eraseIdx {k : ℕ} (l : List (Fin k × ℕ)) (j : Fin l.length) :
    listWeight l = (2 * (l.get j).2 + 1) + listWeight (l.eraseIdx j.1) := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons a t ih =>
    cases j using Fin.cases with
    | zero =>
      simp [listWeight]
    | succ j' =>
      simp only [listWeight, List.map_cons, List.sum_cons, List.get_eq_getElem,
        Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ]
      have h := ih j'
      simp only [listWeight, List.get_eq_getElem] at h
      omega

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma listWeight_cauchyVerts {k : ℕ} {h : Fin k → ℕ}
    (I : ∀ s : Fin k, StrictPart (h s)) :
    listWeight (cauchyVerts I) = ∑ s : Fin k, h s := by
  unfold listWeight cauchyVerts
  rw [List.map_flatMap, list_sum_flatMap]
  have hterm : ∀ s : Fin k,
      (List.map (fun v : Fin k × ℕ => 2 * v.2 + 1)
        (List.map (fun g => (s, g)) ((I s).1.sort (· ≤ ·)))).sum = h s := by
    intro s
    rw [List.map_map]
    change (((I s).1.sort (· ≤ ·)).map (fun g => 2 * g + 1)).sum = h s
    have hsort : (((I s).1.sort (· ≤ ·)).map (fun g => 2 * g + 1)).sum =
        ∑ g ∈ (I s).1, (2 * g + 1) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
      rfl
    exact hsort.trans (I s).2
  simp_rw [hterm]
  rw [Fin.sum_univ_def]

private lemma pfaffianList_eq_zero_of_odd {α R : Type} [CommRing R] (M : α → α → R) :
    ∀ (n : ℕ) (l : List α), l.length = n → n % 2 = 1 → pfaffianList M l = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl hodd
    match l with
    | [] => simp at hl; omega
    | [_] => simp [pfaffianList]
    | a :: b :: rest =>
      have hl' : rest.length + 2 = n := by simpa using hl
      simp only [pfaffianList]
      apply Finset.sum_eq_zero
      intro j _
      have hlen : ((b :: rest).eraseIdx j.1).length = rest.length := by
        rw [List.length_eraseIdx_of_lt j.2]; simp
      have hlt : rest.length < n := by omega
      have hodd' : rest.length % 2 = 1 := by omega
      rw [ih rest.length hlt ((b :: rest).eraseIdx j.1) hlen hodd', mul_zero]

private lemma cauchyKernel_scale {L : Type} [Field L] {c : L} (hc : c ≠ 0) (z w : L) (m n : ℕ) :
    c ^ (m + n + 1) * cauchyKernel (c * z) (c * w) m n = cauchyKernel z w m n := by
  unfold cauchyKernel
  by_cases hzw : z = w
  · rw [if_pos (congrArg (c * ·) hzw), if_pos hzw, mul_zero]
  · have hczw : c * z ≠ c * w := fun h => hzw ((mul_right_inj' hc).mp h)
    rw [if_neg hczw, if_neg hzw]
    have hsub : c * z - c * w = c * (z - w) := by ring
    rw [hsub, mul_inv, mul_pow]
    have hcancel : c ^ (m + n + 1) * c⁻¹ ^ (m + n + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hc, one_pow]
    calc c ^ (m + n + 1) * ((-1 : L) ^ m * (Nat.choose (m + n) m : L) *
          (c⁻¹ ^ (m + n + 1) * (z - w)⁻¹ ^ (m + n + 1)))
        = (c ^ (m + n + 1) * c⁻¹ ^ (m + n + 1)) *
          ((-1 : L) ^ m * (Nat.choose (m + n) m : L) * (z - w)⁻¹ ^ (m + n + 1)) := by ring
      _ = (-1 : L) ^ m * (Nat.choose (m + n) m : L) * (z - w)⁻¹ ^ (m + n + 1) := by
          rw [hcancel, one_mul]

private lemma cauchyPairEntry_scale {L : Type} [Field L] {k : ℕ} {c : L} (hc : c ≠ 0)
    (z : Fin k → L) (a b : Fin k × ℕ) :
    c ^ (a.2 + b.2 + 1) * cauchyPairEntry (fun i => c * z i) a b = cauchyPairEntry z a b := by
  unfold cauchyPairEntry
  split_ifs
  · rw [mul_zero]
  · exact cauchyKernel_scale hc (z a.1) (z b.1) a.2 b.2

private lemma pfaffianList_cauchyPairEntry_scale {L : Type} [Field L] {k : ℕ}
    {c : L} (hc : c ≠ 0) (z : Fin k → L) :
    ∀ (n : ℕ) (l : List (Fin k × ℕ)), l.length = n → n % 2 = 0 →
      c ^ (listWeight l / 2) * pfaffianList (cauchyPairEntry (fun i => c * z i)) l =
        pfaffianList (cauchyPairEntry z) l := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl heven
    match l with
    | [] => simp [pfaffianList, listWeight]
    | [_] => simp at hl; omega
    | a :: b :: rest =>
      have hl' : rest.length + 2 = n := by simpa using hl
      simp only [pfaffianList, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlen : ((b :: rest).eraseIdx j.1).length = rest.length := by
        rw [List.length_eraseIdx_of_lt j.2]; simp
      have hlt : rest.length < n := by omega
      have heven' : rest.length % 2 = 0 := by omega
      have hwt_tail := listWeight_eraseIdx (b :: rest) j
      have hwt_l : listWeight (a :: b :: rest) =
          (2 * a.2 + 1) + ((2 * ((b :: rest).get j).2 + 1) + listWeight ((b :: rest).eraseIdx j.1)) := by
        simp only [listWeight, List.map_cons, List.sum_cons] at hwt_tail ⊢
        omega
      have hwt_rem_even : listWeight ((b :: rest).eraseIdx j.1) % 2 = 0 := by
        rw [listWeight_mod_two, hlen]; exact heven'
      have hdiv : listWeight (a :: b :: rest) / 2 =
          (a.2 + ((b :: rest).get j).2 + 1) + listWeight ((b :: rest).eraseIdx j.1) / 2 := by
        omega
      rw [hdiv, pow_add]
      have hstep := cauchyPairEntry_scale hc z a ((b :: rest).get j)
      have hih := ih rest.length hlt ((b :: rest).eraseIdx j.1) hlen heven'
      calc c ^ (a.2 + ((b :: rest).get j).2 + 1) * c ^ (listWeight ((b :: rest).eraseIdx j.1) / 2) *
            ((-1 : L) ^ j.1 * cauchyPairEntry (fun i => c * z i) a ((b :: rest).get j) *
              pfaffianList (cauchyPairEntry (fun i => c * z i)) ((b :: rest).eraseIdx j.1))
          = (-1 : L) ^ j.1 *
            (c ^ (a.2 + ((b :: rest).get j).2 + 1) * cauchyPairEntry (fun i => c * z i) a ((b :: rest).get j)) *
            (c ^ (listWeight ((b :: rest).eraseIdx j.1) / 2) *
              pfaffianList (cauchyPairEntry (fun i => c * z i)) ((b :: rest).eraseIdx j.1)) := by
            ring
        _ = (-1 : L) ^ j.1 * cauchyPairEntry z a ((b :: rest).get j) *
            pfaffianList (cauchyPairEntry z) ((b :: rest).eraseIdx j.1) := by
            rw [hstep, hih]

private lemma pfaffianList_map_ringHom {L₁ L₂ : Type} [Field L₁] [Field L₂] {k : ℕ}
    (φ : L₁ →+* L₂) (z : Fin k → L₁) :
    ∀ (n : ℕ) (l : List (Fin k × ℕ)), l.length = n →
      φ (pfaffianList (cauchyPairEntry z) l) =
        pfaffianList (cauchyPairEntry (fun i => φ (z i))) l := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl
    match l with
    | [] => simp [pfaffianList]
    | [_] => simp [pfaffianList]
    | a :: b :: rest =>
      have hl' : rest.length + 2 = n := by simpa using hl
      simp only [pfaffianList, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlen : ((b :: rest).eraseIdx j.1).length = rest.length := by
        rw [List.length_eraseIdx_of_lt j.2]; simp
      have hlt : rest.length < n := by omega
      rw [map_mul, map_mul, map_pow, map_neg, map_one, ih rest.length hlt _ hlen]
      congr 2
      unfold cauchyPairEntry cauchyKernel
      by_cases hab : a.1 = ((b :: rest).get j).1
      · rw [if_pos hab, if_pos hab, map_zero]
      · rw [if_neg hab, if_neg hab]
        by_cases hzw : z a.1 = z ((b :: rest).get j).1
        · rw [if_pos hzw, if_pos (congrArg φ hzw), map_zero]
        · rw [if_neg hzw, if_neg (fun h => hzw (φ.injective h))]
          simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_inv₀, map_sub]

/-- Regularity of a rational function at `a : K` (`denom.eval a ≠ 0`). -/
private def IsRegAt {K : Type} [Field K] (a : K) (r : RatFunc K) : Prop :=
  r.denom.eval a ≠ 0

/-- Evaluation of a rational function regular at `a : K`. -/
private def evalRatAt {K : Type} [Field K] (a : K) (r : RatFunc K) : K :=
  r.num.eval a / r.denom.eval a

private lemma isRegAt_algebraMap {K : Type} [Field K] (a : K) (p : Polynomial K) :
    IsRegAt a (algebraMap (Polynomial K) (RatFunc K) p) := by
  simp [IsRegAt, RatFunc.denom_algebraMap]

private lemma evalRatAt_algebraMap {K : Type} [Field K] (a : K) (p : Polynomial K) :
    evalRatAt a (algebraMap (Polynomial K) (RatFunc K) p) = p.eval a := by
  simp [evalRatAt, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

private lemma isRegAt_C {K : Type} [Field K] (a c : K) : IsRegAt a (RatFunc.C c) := by
  rw [← RatFunc.algebraMap_C]; exact isRegAt_algebraMap a (Polynomial.C c)

private lemma evalRatAt_C {K : Type} [Field K] (a c : K) : evalRatAt a (RatFunc.C c) = c := by
  rw [← RatFunc.algebraMap_C, evalRatAt_algebraMap, Polynomial.eval_C]

private lemma isRegAt_X {K : Type} [Field K] (a : K) : IsRegAt a (RatFunc.X : RatFunc K) := by
  rw [← RatFunc.algebraMap_X]; exact isRegAt_algebraMap a Polynomial.X

private lemma evalRatAt_X {K : Type} [Field K] (a : K) : evalRatAt a (RatFunc.X : RatFunc K) = a := by
  rw [← RatFunc.algebraMap_X, evalRatAt_algebraMap, Polynomial.eval_X]

private lemma isRegAt_of_dvd {K : Type} [Field K] {a : K} {r : RatFunc K} {q : Polynomial K}
    (hdvd : r.denom ∣ q) (hq : q.eval a ≠ 0) : IsRegAt a r := by
  rcases hdvd with ⟨t, rfl⟩
  intro h0
  apply hq
  rw [Polynomial.eval_mul, h0, zero_mul]

private lemma isRegAt_add {K : Type} [Field K] {a : K} {x y : RatFunc K}
    (hx : IsRegAt a x) (hy : IsRegAt a y) : IsRegAt a (x + y) := by
  have heq : x + y = algebraMap (Polynomial K) (RatFunc K) (x.num * y.denom + x.denom * y.num) /
      algebraMap (Polynomial K) (RatFunc K) (x.denom * y.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))
        (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)),
      map_add, map_mul, map_mul, map_mul]
  have hdvd : (x + y).denom ∣ x.denom * y.denom := by
    rw [heq]; exact RatFunc.denom_div_dvd _ _
  exact isRegAt_of_dvd hdvd (by rw [Polynomial.eval_mul]; exact mul_ne_zero hx hy)

private lemma evalRatAt_add {K : Type} [Field K] {a : K} {x y : RatFunc K}
    (hx : IsRegAt a x) (hy : IsRegAt a y) :
    evalRatAt a (x + y) = evalRatAt a x + evalRatAt a y := by
  have hxy := isRegAt_add hx hy
  have hrel := congrArg (Polynomial.eval a) (RatFunc.num_denom_add x y)
  simp only [Polynomial.eval_mul, Polynomial.eval_add] at hrel
  unfold evalRatAt
  unfold IsRegAt at hx hy hxy
  field_simp [hx, hy, hxy]
  linear_combination hrel

private lemma isRegAt_mul {K : Type} [Field K] {a : K} {x y : RatFunc K}
    (hx : IsRegAt a x) (hy : IsRegAt a y) : IsRegAt a (x * y) := by
  have heq : x * y = algebraMap (Polynomial K) (RatFunc K) (x.num * y.num) /
      algebraMap (Polynomial K) (RatFunc K) (x.denom * y.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  have hdvd : (x * y).denom ∣ x.denom * y.denom := by
    rw [heq]; exact RatFunc.denom_div_dvd _ _
  exact isRegAt_of_dvd hdvd (by rw [Polynomial.eval_mul]; exact mul_ne_zero hx hy)

private lemma evalRatAt_mul {K : Type} [Field K] {a : K} {x y : RatFunc K}
    (hx : IsRegAt a x) (hy : IsRegAt a y) :
    evalRatAt a (x * y) = evalRatAt a x * evalRatAt a y := by
  have hxy := isRegAt_mul hx hy
  have hrel := congrArg (Polynomial.eval a) (RatFunc.num_denom_mul x y)
  simp only [Polynomial.eval_mul] at hrel
  unfold evalRatAt
  unfold IsRegAt at hx hy hxy
  field_simp [hx, hy, hxy]
  linear_combination hrel

private lemma isRegAt_pow {K : Type} [Field K] {a : K} {x : RatFunc K}
    (hx : IsRegAt a x) (m : ℕ) : IsRegAt a (x ^ m) := by
  induction m with
  | zero => simpa using isRegAt_C a (1 : K)
  | succ m ih => rw [pow_succ]; exact isRegAt_mul ih hx

private lemma evalRatAt_pow {K : Type} [Field K] {a : K} {x : RatFunc K}
    (hx : IsRegAt a x) (m : ℕ) : evalRatAt a (x ^ m) = (evalRatAt a x) ^ m := by
  induction m with
  | zero => simpa using evalRatAt_C a (1 : K)
  | succ m ih => rw [pow_succ, pow_succ, evalRatAt_mul (isRegAt_pow hx m) hx, ih]

private lemma isRegAt_sum {K : Type} [Field K] {ι : Type*} (s : Finset ι) {a : K}
    (f : ι → RatFunc K) (hf : ∀ i ∈ s, IsRegAt a (f i)) :
    IsRegAt a (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isRegAt_C a (0 : K)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact isRegAt_add (hf i (Finset.mem_insert_self i t))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma evalRatAt_sum {K : Type} [Field K] {ι : Type*} (s : Finset ι) {a : K}
    (f : ι → RatFunc K) (hf : ∀ i ∈ s, IsRegAt a (f i)) :
    evalRatAt a (∑ i ∈ s, f i) = ∑ i ∈ s, evalRatAt a (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using evalRatAt_C a (0 : K)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      evalRatAt_add (hf i (Finset.mem_insert_self i t))
        (isRegAt_sum t f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma isRegAt_inv_algebraMap {K : Type} [Field K] {a : K} {p : Polynomial K}
    (hp : p.eval a ≠ 0) :
    IsRegAt a (algebraMap (Polynomial K) (RatFunc K) p)⁻¹ := by
  have heq : (algebraMap (Polynomial K) (RatFunc K) p)⁻¹ =
      algebraMap (Polynomial K) (RatFunc K) 1 / algebraMap (Polynomial K) (RatFunc K) p := by
    rw [map_one, one_div]
  have hdvd : ((algebraMap (Polynomial K) (RatFunc K) p)⁻¹).denom ∣ p := by
    rw [heq]; exact RatFunc.denom_div_dvd 1 p
  exact isRegAt_of_dvd hdvd hp

private lemma evalRatAt_inv_algebraMap {K : Type} [Field K] {a : K} {p : Polynomial K}
    (hp : p.eval a ≠ 0) :
    evalRatAt a (algebraMap (Polynomial K) (RatFunc K) p)⁻¹ = (p.eval a)⁻¹ := by
  have hinv := isRegAt_inv_algebraMap hp
  have h1 : evalRatAt a (algebraMap (Polynomial K) (RatFunc K) p *
      (algebraMap (Polynomial K) (RatFunc K) p)⁻¹) = 1 := by
    have hp0 : p ≠ 0 := fun h => hp (by simp [h])
    rw [mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero hp0)]
    simpa using evalRatAt_C a (1 : K)
  rw [evalRatAt_mul (isRegAt_algebraMap a p) hinv, evalRatAt_algebraMap] at h1
  exact (eq_inv_of_mul_eq_one_right h1)

private lemma pfaffianList_z_rat_reg_and_eval {K : Type} [Field K] {k : ℕ}
    (μ ν : Fin k → K) {a : K} (hinj : Function.Injective (fun i : Fin k => μ i * a + ν i)) :
    let z_rat : Fin k → RatFunc K := fun i => RatFunc.C (μ i) * RatFunc.X + RatFunc.C (ν i)
    ∀ (n : ℕ) (l : List (Fin k × ℕ)), l.length = n →
      IsRegAt a (pfaffianList (cauchyPairEntry z_rat) l) ∧
      evalRatAt a (pfaffianList (cauchyPairEntry z_rat) l) =
        pfaffianList (cauchyPairEntry (fun i => μ i * a + ν i)) l := by
  intro z_rat
  have hentry : ∀ u v : Fin k × ℕ,
      IsRegAt a (cauchyPairEntry z_rat u v) ∧
      evalRatAt a (cauchyPairEntry z_rat u v) =
        cauchyPairEntry (fun i => μ i * a + ν i) u v := by
    intro u v
    unfold cauchyPairEntry
    split_ifs with huv
    · exact ⟨by simpa using isRegAt_C a (0 : K), by simpa using evalRatAt_C a (0 : K)⟩
    · unfold cauchyKernel
      have hlin_eval : (Polynomial.C (μ u.1 - μ v.1) * Polynomial.X +
          Polynomial.C (ν u.1 - ν v.1)).eval a =
          (μ u.1 * a + ν u.1) - (μ v.1 * a + ν v.1) := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hdiff_ne_a : (μ u.1 * a + ν u.1) - (μ v.1 * a + ν v.1) ≠ 0 :=
        sub_ne_zero.mpr fun heq => huv (hinj heq)
      have hlin_ne_a : (Polynomial.C (μ u.1 - μ v.1) * Polynomial.X +
          Polynomial.C (ν u.1 - ν v.1)).eval a ≠ 0 := by
        rwa [hlin_eval]
      have hlin_eq : z_rat u.1 - z_rat v.1 =
          algebraMap (Polynomial K) (RatFunc K)
            (Polynomial.C (μ u.1 - μ v.1) * Polynomial.X + Polynomial.C (ν u.1 - ν v.1)) := by
        simp only [z_rat, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_sub]
        ring
      have hzrat_ne : z_rat u.1 ≠ z_rat v.1 := by
        intro heq
        have h0 : (algebraMap (Polynomial K) (RatFunc K)
            (Polynomial.C (μ u.1 - μ v.1) * Polynomial.X + Polynomial.C (ν u.1 - ν v.1))) = 0 := by
          rw [← hlin_eq, heq, sub_self]
        have hp0 : Polynomial.C (μ u.1 - μ v.1) * Polynomial.X + Polynomial.C (ν u.1 - ν v.1) = 0 :=
          (RatFunc.algebraMap_injective K) (by simpa using h0)
        exact hlin_ne_a (by rw [hp0, Polynomial.eval_zero])
      have hza_ne : μ u.1 * a + ν u.1 ≠ μ v.1 * a + ν v.1 := sub_ne_zero.mp hdiff_ne_a
      rw [if_neg hzrat_ne, if_neg hza_ne, hlin_eq]
      have hconst_reg : IsRegAt a ((-1 : RatFunc K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc K)) := by
        have : ((-1 : RatFunc K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc K)) =
            RatFunc.C ((-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K)) := by
          simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        rw [this]; exact isRegAt_C a _
      have hinv_reg := isRegAt_pow (isRegAt_inv_algebraMap hlin_ne_a) (u.2 + v.2 + 1)
      refine ⟨isRegAt_mul hconst_reg hinv_reg, ?_⟩
      rw [evalRatAt_mul hconst_reg hinv_reg, evalRatAt_pow (isRegAt_inv_algebraMap hlin_ne_a),
        evalRatAt_inv_algebraMap hlin_ne_a, hlin_eval]
      have : ((-1 : RatFunc K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc K)) =
          RatFunc.C ((-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K)) := by
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      rw [this, evalRatAt_C]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl
    match l with
    | [] =>
      simp only [pfaffianList]
      exact ⟨by simpa using isRegAt_C a (1 : K), by simpa using evalRatAt_C a (1 : K)⟩
    | [_] =>
      simp only [pfaffianList]
      exact ⟨by simpa using isRegAt_C a (0 : K), by simpa using evalRatAt_C a (0 : K)⟩
    | u :: v :: rest =>
      have hl' : rest.length + 2 = n := by simpa using hl
      simp only [pfaffianList]
      have hterm : ∀ j : Fin (v :: rest).length,
          IsRegAt a ((-1 : RatFunc K) ^ j.1 * cauchyPairEntry z_rat u ((v :: rest).get j) *
            pfaffianList (cauchyPairEntry z_rat) ((v :: rest).eraseIdx j.1)) ∧
          evalRatAt a ((-1 : RatFunc K) ^ j.1 * cauchyPairEntry z_rat u ((v :: rest).get j) *
            pfaffianList (cauchyPairEntry z_rat) ((v :: rest).eraseIdx j.1)) =
            (-1 : K) ^ j.1 * cauchyPairEntry (fun i => μ i * a + ν i) u ((v :: rest).get j) *
              pfaffianList (cauchyPairEntry (fun i => μ i * a + ν i)) ((v :: rest).eraseIdx j.1) := by
        intro j
        have hlen : ((v :: rest).eraseIdx j.1).length = rest.length := by
          rw [List.length_eraseIdx_of_lt j.2]; simp
        have hlt : rest.length < n := by omega
        have h1 := ih rest.length hlt _ hlen
        have h2 := hentry u ((v :: rest).get j)
        have hsign_eq : (-1 : RatFunc K) ^ j.1 = RatFunc.C ((-1 : K) ^ j.1) := by
          simp only [map_pow, map_neg, map_one]
        have hsign_reg : IsRegAt a ((-1 : RatFunc K) ^ j.1) := by
          rw [hsign_eq]; exact isRegAt_C a _
        refine ⟨isRegAt_mul (isRegAt_mul hsign_reg h2.1) h1.1, ?_⟩
        rw [evalRatAt_mul (isRegAt_mul hsign_reg h2.1) h1.1,
          evalRatAt_mul hsign_reg h2.1, hsign_eq, evalRatAt_C, h2.2, h1.2]
      refine ⟨isRegAt_sum Finset.univ _ fun j _ => (hterm j).1, ?_⟩
      rw [evalRatAt_sum Finset.univ _ fun j _ => (hterm j).1]
      exact Finset.sum_congr rfl fun j _ => (hterm j).2

/-! ## Section 4: `RatFunc K` automorphisms, `PowerSeries` order, and `ℙ¹` degree-sum bound -/

private lemma eval₂_shift_eq_comp {K : Type} [Field K] (α : K) (g : Polynomial K) :
    Polynomial.eval₂RingHom RatFunc.C (RatFunc.C α + RatFunc.X) g =
      algebraMap (Polynomial K) (RatFunc K) (g.comp (Polynomial.C α + Polynomial.X)) := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.add_comp, map_add, ih₁, ih₂]
  | monomial m c =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.monomial_comp]
    simp only [map_mul, map_pow, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private def shiftRatFunc {K : Type} [Field K] (α : K) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (g := Polynomial.eval₂RingHom RatFunc.C (RatFunc.C α + RatFunc.X)) (by
    intro p q hpq
    rw [eval₂_shift_eq_comp α p, eval₂_shift_eq_comp α q] at hpq
    have hc := (RatFunc.algebraMap_injective K) hpq
    have hback := congrArg (fun g : Polynomial K => g.comp (Polynomial.C (-α) + Polynomial.X)) hc
    simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp] at hback
    have hid : Polynomial.C α + (Polynomial.C (-α) + Polynomial.X) = Polynomial.X := by
      rw [← add_assoc, ← Polynomial.C_add, add_neg_cancel, Polynomial.C_0, zero_add]
    simpa [hid] using hback)

private lemma shiftRatFunc_algebraMap {K : Type} [Field K] (α : K) (g : Polynomial K) :
    shiftRatFunc α (algebraMap (Polynomial K) (RatFunc K) g) =
      algebraMap (Polynomial K) (RatFunc K) (g.comp (Polynomial.C α + Polynomial.X)) := by
  unfold shiftRatFunc
  exact (IsFractionRing.lift_algebraMap _ g).trans (eval₂_shift_eq_comp α g)

private lemma shiftRatFunc_C {K : Type} [Field K] (α c : K) :
    shiftRatFunc α (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, shiftRatFunc_algebraMap, Polynomial.C_comp, RatFunc.algebraMap_C]

private lemma shiftRatFunc_X {K : Type} [Field K] (α : K) :
    shiftRatFunc α (RatFunc.X : RatFunc K) = RatFunc.C α + RatFunc.X := by
  rw [← RatFunc.algebraMap_X, shiftRatFunc_algebraMap, Polynomial.X_comp, map_add,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private lemma X_pow_mul_eval₂_inv {K : Type} [Field K] (g : Polynomial K) :
    (RatFunc.X : RatFunc K) ^ g.natDegree *
      Polynomial.eval₂RingHom RatFunc.C (RatFunc.X⁻¹) g =
      algebraMap (Polynomial K) (RatFunc K) g.reverse := by
  have hrev_sum : g.reverse =
      ∑ i ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (g.coeff i) * Polynomial.X ^ (g.natDegree - i) := by
    ext n
    rw [Polynomial.coeff_reverse, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hn : n ≤ g.natDegree
    · rw [Finset.sum_eq_single (g.natDegree - n)]
      · have hsub : n = g.natDegree - (g.natDegree - n) := by omega
        rw [if_pos hsub, mul_one, Polynomial.revAt_le hn]
      · intro i hi hne
        have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [if_neg (by omega), mul_zero]
      · intro hnot
        exfalso; apply hnot; exact Finset.mem_range.mpr (by omega)
    · have hgt : g.natDegree < n := by omega
      rw [Polynomial.revAt_eq_self_of_lt hgt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [if_neg (by omega), mul_zero]
  conv_lhs => arg 2; rw [Polynomial.as_sum_range_C_mul_X_pow g]
  rw [hrev_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hpow : (RatFunc.X : RatFunc K) ^ g.natDegree * (RatFunc.X : RatFunc K)⁻¹ ^ i =
      (RatFunc.X : RatFunc K) ^ (g.natDegree - i) := by
    have hsplit : g.natDegree = (g.natDegree - i) + i := by omega
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ RatFunc.X_ne_zero, one_pow, mul_one]
  calc (RatFunc.X : RatFunc K) ^ g.natDegree *
        (RatFunc.C (g.coeff i) * (RatFunc.X : RatFunc K)⁻¹ ^ i)
      = RatFunc.C (g.coeff i) *
        ((RatFunc.X : RatFunc K) ^ g.natDegree * (RatFunc.X : RatFunc K)⁻¹ ^ i) := by ring
    _ = RatFunc.C (g.coeff i) * (RatFunc.X : RatFunc K) ^ (g.natDegree - i) := by rw [hpow]

private lemma reverse_eval_zero {K : Type} [Field K] (g : Polynomial K) :
    g.reverse.eval 0 = g.leadingCoeff := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reverse,
    Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, Polynomial.leadingCoeff]

private def invRatFunc {K : Type} [Field K] : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (g := Polynomial.eval₂RingHom RatFunc.C (RatFunc.X⁻¹)) (by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro g hg
    by_contra hg0
    have h1 := X_pow_mul_eval₂_inv g
    rw [hg, mul_zero] at h1
    have hrev0 : g.reverse = 0 := (RatFunc.algebraMap_injective K) (by simpa using h1.symm)
    have hlc0 : g.leadingCoeff = 0 := by rw [← reverse_eval_zero, hrev0, Polynomial.eval_zero]
    exact hg0 (Polynomial.leadingCoeff_eq_zero.mp hlc0))

private lemma invRatFunc_algebraMap {K : Type} [Field K] (g : Polynomial K) :
    invRatFunc (algebraMap (Polynomial K) (RatFunc K) g) =
      Polynomial.eval₂RingHom RatFunc.C (RatFunc.X⁻¹) g := by
  unfold invRatFunc
  exact IsFractionRing.lift_algebraMap _ g

private lemma invRatFunc_C {K : Type} [Field K] (c : K) :
    invRatFunc (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, invRatFunc_algebraMap, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, RatFunc.algebraMap_C]

private lemma invRatFunc_X {K : Type} [Field K] :
    invRatFunc (RatFunc.X : RatFunc K) = (RatFunc.X : RatFunc K)⁻¹ := by
  rw [← RatFunc.algebraMap_X, invRatFunc_algebraMap, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, RatFunc.algebraMap_X]

private lemma rootMultiplicity_zero_of_powerSeries {K : Type} [Field K]
    (P Q : Polynomial K) (S : PowerSeries K) (n : ℕ)
    (hQ0 : Q.eval 0 ≠ 0)
    (hPS : (P : PowerSeries K) = (Q : PowerSeries K) * S)
    (hS_lt : ∀ m < n, PowerSeries.coeff m S = 0)
    (hS_n : PowerSeries.coeff n S ≠ 0) :
    P ≠ 0 ∧ P.rootMultiplicity 0 = n := by
  have hP_lt : ∀ m < n, P.coeff m = 0 := by
    intro m hm
    have h1 : P.coeff m = PowerSeries.coeff m (P : PowerSeries K) := by
      simp [Polynomial.coeff_coe]
    rw [h1, hPS, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hp2 : p.2 < n := lt_of_le_of_lt (Nat.le_of_add_left_le (Finset.mem_antidiagonal.mp hp).le) hm
    rw [hS_lt p.2 hp2, mul_zero]
  have hP_n : P.coeff n ≠ 0 := by
    have h1 : P.coeff n = PowerSeries.coeff n (P : PowerSeries K) := by
      simp [Polynomial.coeff_coe]
    rw [h1, hPS, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (0, n)]
    · have hQ : PowerSeries.coeff 0 (Q : PowerSeries K) = Q.eval 0 := by
        rw [Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
      rw [hQ]
      exact mul_ne_zero hQ0 hS_n
    · intro p hp hne
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      have hp2 : p.2 < n := by
        by_contra hge
        have hp2_eq : p.2 = n := by omega
        have hp1_eq : p.1 = 0 := by omega
        exact hne (Prod.ext hp1_eq hp2_eq)
      rw [hS_lt p.2 hp2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot
  have hP_ne : P ≠ 0 := fun h => hP_n (by simp [h])
  refine ⟨hP_ne, ?_⟩
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
  apply le_antisymm
  · exact Polynomial.natTrailingDegree_le_of_ne_zero hP_n
  · exact Polynomial.le_natTrailingDegree hP_ne hP_lt

private lemma sum_rootMultiplicity_le_natDegree {K : Type} [Field K]
    (p : Polynomial K) (F : Finset K) :
    ∑ a ∈ F, p.rootMultiplicity a ≤ p.natDegree := by
  have hcnt : ∑ a ∈ F, p.rootMultiplicity a = ∑ a ∈ F, p.roots.count a := by
    refine Finset.sum_congr rfl fun a _ => (Polynomial.count_roots p).symm
  rw [hcnt]
  have hle_card : ∑ a ∈ F, p.roots.count a ≤ p.roots.card := by
    have hfilt : (p.roots.filter (· ∈ F)).card = ∑ a ∈ F, p.roots.count a := by
      induction p.roots using Multiset.induction_on with
      | empty => simp
      | cons x s ih =>
        by_cases hx : x ∈ F
        · rw [Multiset.filter_cons_of_pos _ hx, Multiset.card_cons, ih]
          simp_rw [Multiset.count_cons]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' F x, if_pos hx, add_comm]
        · rw [Multiset.filter_cons_of_neg _ hx, ih]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Multiset.count_cons, if_neg (fun (h : a = x) => hx (h ▸ ha)), add_zero]
    rw [← hfilt]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  exact le_trans hle_card (Polynomial.card_roots' p)

private lemma sum_rootMultiplicity_eq_natDegree_of_algClosed {K : Type} [Field K] [IsAlgClosed K]
    {p : Polynomial K} (hp : p ≠ 0) (F : Finset K)
    (hroots : ∀ a : K, p.eval a = 0 → a ∈ F) :
    ∑ a ∈ F, p.rootMultiplicity a = p.natDegree := by
  have hcnt : ∑ a ∈ F, p.rootMultiplicity a = ∑ a ∈ F, p.roots.count a :=
    Finset.sum_congr rfl fun a _ => (Polynomial.count_roots p).symm
  rw [hcnt, ← IsAlgClosed.card_roots_eq_natDegree (p := p)]
  have hfilt : p.roots.filter (· ∈ F) = p.roots := by
    rw [Multiset.filter_eq_self]
    intro a ha
    exact hroots a ((Polynomial.mem_roots hp).mp ha)
  have hcard : (p.roots.filter (· ∈ F)).card = ∑ a ∈ F, p.roots.count a := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      by_cases hx : x ∈ F
      · rw [Multiset.filter_cons_of_pos _ hx, Multiset.card_cons, ih]
        simp_rw [Multiset.count_cons]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' F x, if_pos hx, add_comm]
      · rw [Multiset.filter_cons_of_neg _ hx, ih]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Multiset.count_cons, if_neg (fun (h : a = x) => hx (h ▸ ha)), add_zero]
  rw [← hcard, hfilt]

/-! ## Section 5: Tensor objects on `Fintype` bases, sum bound, and subspace separation -/

@[reducible]
private def mkFintypeObj (K : Type) [Field K] {k : ℕ} (α : Fin k → Type) [∀ s, Fintype (α s)]
    (t : PiTensorProduct K (fun s => α s → K)) : MME.TensorObj K k where
  V := fun s => α s → K
  acg := fun _ => inferInstance
  mod := fun _ => inferInstance
  fin := fun _ => inferInstance
  t := t

private def fintypeToFinObjEquiv (K : Type) [Field K] {k : ℕ} (α : Fin k → Type)
    [∀ s, Fintype (α s)] :
    PiTensorProduct K (fun s => α s → K) ≃ₗ[K]
      PiTensorProduct K (finSpace K (fun s => Fintype.card (α s))) :=
  let e : ∀ s : Fin k, (α s → K) ≃ₗ[K] finSpace K (fun s => Fintype.card (α s)) s :=
    fun s => LinearEquiv.funCongrLeft K K (Fintype.equivFin (α s)).symm
  LinearEquiv.ofLinearMap
    (PiTensorProduct.map (fun s => (e s).toLinearMap))
    (PiTensorProduct.map (fun s => (e s).symm.toLinearMap))
    (by
      rw [← PiTensorProduct.map_comp]
      have h : (fun s => (e s).toLinearMap ∘ₗ (e s).symm.toLinearMap) =
          (fun s => LinearMap.id) := by
        funext s; ext x; simp
      rw [h, PiTensorProduct.map_id])
    (by
      rw [← PiTensorProduct.map_comp]
      have h : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) =
          (fun s => LinearMap.id) := by
        funext s; ext x; simp
      rw [h, PiTensorProduct.map_id])

private lemma mkFintypeObj_eval_eq_mkFinObj {K : Type} [Field K] {k : ℕ} (hk : 1 < k)
    (P : Price K k hk) (α : Fin k → Type) [∀ s, Fintype (α s)]
    (t : PiTensorProduct K (fun s => α s → K)) (ht : t ≠ 0) :
    P.eval (mkFintypeObj K α t) =
      P.eval (mkFinObj K (fun s => Fintype.card (α s)) (fintypeToFinObjEquiv K α t)) := by
  have hmono := (price_basics.1 K hk P).2.2.1
  let e : ∀ s : Fin k, (α s → K) ≃ₗ[K] finSpace K (fun s => Fintype.card (α s)) s :=
    fun s => LinearEquiv.funCongrLeft K K (Fintype.equivFin (α s)).symm
  have ht' : (fintypeToFinObjEquiv K α t) ≠ 0 := by
    intro h0; exact ht ((fintypeToFinObjEquiv K α).injective (by simpa using h0))
  have h1 : MME.TensorObj.Restrict (mkFintypeObj K α t)
      (mkFinObj K (fun s => Fintype.card (α s)) (fintypeToFinObjEquiv K α t)) := by
    refine ⟨fun s => (e s).symm.toLinearMap, ?_⟩
    exact (fintypeToFinObjEquiv K α).symm_apply_apply t
  have h2 : MME.TensorObj.Restrict
      (mkFinObj K (fun s => Fintype.card (α s)) (fintypeToFinObjEquiv K α t))
      (mkFintypeObj K α t) :=
    ⟨fun s => (e s).toLinearMap, rfl⟩
  exact le_antisymm (hmono _ _ h1 ht) (hmono _ _ h2 ht')

private lemma price_sum_bound_fintype {K : Type} [Field K] {k : ℕ} (hk : 1 < k)
    (P : Price K k hk) (α : Fin k → Type) [∀ s, Fintype (α s)]
    {m : ℕ} (hm : 0 < m) (f : Fin m → PiTensorProduct K (fun s => α s → K)) (B : ℝ)
    (hsum_ne : (∑ j : Fin m, f j) ≠ 0)
    (hf : ∀ j : Fin m, f j ≠ 0 → P.eval (mkFintypeObj K α (f j)) ≤ B) :
    P.eval (mkFintypeObj K α (∑ j : Fin m, f j)) ≤ B + P.scale * Real.log (m : ℝ) := by
  let Φ := fintypeToFinObjEquiv K α
  rw [mkFintypeObj_eval_eq_mkFinObj hk P α _ hsum_ne, map_sum]
  have hsum_ne' : (∑ j : Fin m, Φ (f j)) ≠ 0 := by
    rw [← map_sum]
    intro h0; exact hsum_ne (Φ.injective (by simpa using h0))
  refine (price_basics.1 K hk P).2.2.2.2.2.2 (fun s => Fintype.card (α s)) hm
    (fun j => Φ (f j)) B hsum_ne' ?_
  intro j hj
  have hfj : f j ≠ 0 := fun h0 => hj (by rw [h0, map_zero])
  rw [← mkFintypeObj_eval_eq_mkFinObj hk P α (f j) hfj]
  exact hf j hfj

private lemma piTensor_map_smul_zero {K : Type} [Field K] {k : ℕ} (hk : 0 < k)
    (V : Fin k → Type) [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)] (c : K)
    (t : PiTensorProduct K V) :
    PiTensorProduct.map
      (fun s : Fin k => if s = ⟨0, hk⟩ then c • (LinearMap.id : V s →ₗ[K] V s) else LinearMap.id)
      t = c • t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    rw [map_smul, PiTensorProduct.map_tprod]
    have hfun : (fun s : Fin k =>
        (if s = ⟨0, hk⟩ then c • (LinearMap.id : V s →ₗ[K] V s) else LinearMap.id) (v s)) =
        Function.update v ⟨0, hk⟩ (c • v ⟨0, hk⟩) := by
      funext s
      by_cases hs : s = ⟨0, hk⟩
      · subst hs; simp
      · simp [hs]
    rw [hfun, MultilinearMap.map_update_smul, Function.update_eq_self, smul_comm]
  | add x y ihx ihy =>
    rw [map_add, ihx, ihy, smul_add]

private lemma price_smul_eq_fintype {K : Type} [Field K] {k : ℕ} (hk : 1 < k)
    (P : Price K k hk) (α : Fin k → Type) [∀ s, Fintype (α s)]
    {c : K} (hc : c ≠ 0) {t : PiTensorProduct K (fun s => α s → K)} (ht : t ≠ 0) :
    P.eval (mkFintypeObj K α (c • t)) = P.eval (mkFintypeObj K α t) := by
  have h0k : 0 < k := by omega
  have hct : c • t ≠ 0 := smul_ne_zero hc ht
  have hmono := (price_basics.1 K hk P).2.2.1
  have h1 : MME.TensorObj.Restrict (mkFintypeObj K α (c • t)) (mkFintypeObj K α t) :=
    ⟨fun s => if s = ⟨0, h0k⟩ then c • LinearMap.id else LinearMap.id,
      piTensor_map_smul_zero h0k _ c t⟩
  have h2 : MME.TensorObj.Restrict (mkFintypeObj K α t) (mkFintypeObj K α (c • t)) := by
    refine ⟨fun s => if s = ⟨0, h0k⟩ then c⁻¹ • LinearMap.id else LinearMap.id, ?_⟩
    rw [piTensor_map_smul_zero h0k _ c⁻¹ (c • t), inv_smul_smul₀ hc]
  exact le_antisymm (hmono _ _ h1 hct) (hmono _ _ h2 ht)

private lemma exists_functional_vanishing_on_submodule {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] (W : Submodule K V) {v : V} (hv : v ∉ W) :
    ∃ Ξ : V →ₗ[K] K, (∀ w ∈ W, Ξ w = 0) ∧ Ξ v ≠ 0 := by
  let q : V ⧸ W := Submodule.Quotient.mk v
  have hq : q ≠ 0 := by
    intro h0
    exact hv ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let B := Module.Free.chooseBasis K (V ⧸ W)
  have hrepr : B.repr q ≠ 0 := fun h0 => hq (B.repr.injective (by simpa using h0))
  have hex : ∃ i, B.repr q i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hrepr (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  refine ⟨(B.coord i).comp (Submodule.mkQ W), ?_, ?_⟩
  · intro w hw
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
  · simpa [q, Module.Basis.coord_apply] using hi

private lemma mem_span_image_fintype {K V ι : Type} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι] (g : ι → V) (S : Set ι) {v : V}
    (hv : v ∈ Submodule.span K (g '' S)) :
    ∃ c : ι → K, (∀ i, c i ≠ 0 → i ∈ S) ∧ v = ∑ i : ι, c i • g i := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · exact hji ▸ hi
      · exact absurd (Pi.single_eq_of_ne hji 1) hj
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
  | zero =>
    exact ⟨0, fun _ h => absurd rfl h, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨c₁, hc₁, rfl⟩ := ihx
    obtain ⟨c₂, hc₂, rfl⟩ := ihy
    refine ⟨c₁ + c₂, ?_, ?_⟩
    · intro i hi
      by_cases h1 : c₁ i = 0
      · apply hc₂ i; intro h2; apply hi; simp [h1, h2]
      · exact hc₁ i h1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp [add_smul]
  | smul a x _ ihx =>
    obtain ⟨c, hc, rfl⟩ := ihx
    refine ⟨a • c, ?_, ?_⟩
    · intro i hi
      apply hc i; intro h0; apply hi; simp [h0]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]

/-! ## Section 6: Two-node edge-tensor restriction and cluster price upper bound -/

private lemma relabelObj_castAdd2_t_ne_zero {K : Type} [Field K] {k : ℕ}
    (T : MME.TensorObj K k) (hT : T.t ≠ 0) :
    (relabelObj K (Fin.castAdd 2) T).t ≠ 0 := by
  let emb : Fin k → Fin (k + 2) := Fin.castAdd 2
  let Vrel : Fin (k + 2) → Type :=
    fun j => PiTensorProduct K (fun i : { i : Fin k // emb i = j } => T.V i.1)
  let toSingle : ∀ i : Fin k, Vrel (emb i) →ₗ[K] T.V i := fun i =>
    PiTensorProduct.lift
      { toFun := fun v => v ⟨i, rfl⟩
        map_update_add' := fun v r x y => by
          have hr : r = ⟨i, rfl⟩ := Subtype.ext (Fin.castAdd_injective k 2 r.2)
          subst hr; simp
        map_update_smul' := fun v r c x => by
          have hr : r = ⟨i, rfl⟩ := Subtype.ext (Fin.castAdd_injective k 2 r.2)
          subst hr; simp }
  let toScalar : ∀ r : Fin 2, Vrel (Fin.natAdd k r) →ₗ[K] K := fun r =>
    PiTensorProduct.lift
      { toFun := fun _ => (1 : K)
        map_update_add' := fun _ i₀ _ _ => by
          exfalso; have := congrArg Fin.val i₀.2
          simp only [emb, Fin.val_castAdd, Fin.val_natAdd] at this; omega
        map_update_smul' := fun _ i₀ _ _ => by
          exfalso; have := congrArg Fin.val i₀.2
          simp only [emb, Fin.val_castAdd, Fin.val_natAdd] at this; omega }
  have htoSingle : ∀ (i : Fin k) (v : ∀ j : Fin k, T.V j),
      toSingle i (tprod K (fun j : { j : Fin k // emb j = emb i } => v j.1)) = v i := by
    intro i v; exact PiTensorProduct.lift.tprod _
  have htoScalar : ∀ (r : Fin 2) (v : ∀ j : Fin k, T.V j),
      toScalar r (tprod K (fun j : { j : Fin k // emb j = Fin.natAdd k r } => v j.1)) = 1 := by
    intro r v; exact PiTensorProduct.lift.tprod _
  let k0 : Fin (k + 2) := Fin.natAdd k 0
  let k1 : Fin (k + 2) := Fin.natAdd k 1
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  have hemb_ne_nat : ∀ (i : Fin k) (r : Fin 2), emb i ≠ Fin.natAdd k r := by
    intro i r h; have := congrArg Fin.val h; simp [emb] at this; omega
  let unrelM : MultilinearMap K Vrel (PiTensorProduct K T.V) :=
    { toFun := fun w =>
        (toScalar 0 (w k0) * toScalar 1 (w k1)) •
          tprod K (s := T.V) (fun i : Fin k => toSingle i (w (emb i)))
      map_update_add' := fun w j₀ x y => by
        revert x y
        refine Fin.addCases (m := k) (n := 2) ?_ ?_ j₀
        · intro i₀ x y
          have hvec : ∀ z : Vrel (emb i₀),
              (fun i : Fin k => toSingle i (Function.update w (emb i₀) z (emb i))) =
              Function.update (fun i : Fin k => toSingle i (w (emb i))) i₀ (toSingle i₀ z) := by
            intro z; funext i
            by_cases hi : i = i₀
            · subst hi; simp
            · have hne : emb i ≠ emb i₀ := fun h => hi (Fin.castAdd_injective k 2 h)
              simp [Function.update_of_ne hi, Function.update_of_ne hne]
          change (toScalar 0 (Function.update w (emb i₀) (x + y) k0) *
              toScalar 1 (Function.update w (emb i₀) (x + y) k1)) •
              tprod K (fun i => toSingle i (Function.update w (emb i₀) (x + y) (emb i))) = _
          rw [Function.update_of_ne (hemb_ne_nat i₀ 0).symm,
            Function.update_of_ne (hemb_ne_nat i₀ 1).symm,
            Function.update_of_ne (hemb_ne_nat i₀ 0).symm,
            Function.update_of_ne (hemb_ne_nat i₀ 1).symm,
            Function.update_of_ne (hemb_ne_nat i₀ 0).symm,
            Function.update_of_ne (hemb_ne_nat i₀ 1).symm,
            hvec (x + y), hvec x, hvec y, map_add, MultilinearMap.map_update_add, smul_add]
        · intro r₀ x y
          fin_cases r₀
          · have hvec : ∀ z : Vrel k0,
                (fun i : Fin k => toSingle i (Function.update w k0 z (emb i))) =
                (fun i : Fin k => toSingle i (w (emb i))) := fun z => by
              funext i; rw [Function.update_of_ne (hemb_ne_nat i 0)]
            change (toScalar 0 (Function.update w k0 (x + y) k0) *
                toScalar 1 (Function.update w k0 (x + y) k1)) •
                tprod K (fun i => toSingle i (Function.update w k0 (x + y) (emb i))) =
              (toScalar 0 (Function.update w k0 x k0) *
                toScalar 1 (Function.update w k0 x k1)) •
                tprod K (fun i => toSingle i (Function.update w k0 x (emb i))) +
              (toScalar 0 (Function.update w k0 y k0) *
                toScalar 1 (Function.update w k0 y k1)) •
                tprod K (fun i => toSingle i (Function.update w k0 y (emb i)))
            rw [Function.update_self, Function.update_self, Function.update_self,
              Function.update_of_ne hk01.symm, Function.update_of_ne hk01.symm,
              Function.update_of_ne hk01.symm, hvec, hvec, hvec, map_add, add_mul, add_smul]
          · have hvec : ∀ z : Vrel k1,
                (fun i : Fin k => toSingle i (Function.update w k1 z (emb i))) =
                (fun i : Fin k => toSingle i (w (emb i))) := fun z => by
              funext i; rw [Function.update_of_ne (hemb_ne_nat i 1)]
            change (toScalar 0 (Function.update w k1 (x + y) k0) *
                toScalar 1 (Function.update w k1 (x + y) k1)) •
                tprod K (fun i => toSingle i (Function.update w k1 (x + y) (emb i))) =
              (toScalar 0 (Function.update w k1 x k0) *
                toScalar 1 (Function.update w k1 x k1)) •
                tprod K (fun i => toSingle i (Function.update w k1 x (emb i))) +
              (toScalar 0 (Function.update w k1 y k0) *
                toScalar 1 (Function.update w k1 y k1)) •
                tprod K (fun i => toSingle i (Function.update w k1 y (emb i)))
            rw [Function.update_self, Function.update_self, Function.update_self,
              Function.update_of_ne hk01, Function.update_of_ne hk01,
              Function.update_of_ne hk01, hvec, hvec, hvec, map_add, mul_add, add_smul]
      map_update_smul' := fun w j₀ c x => by
        revert x
        refine Fin.addCases (m := k) (n := 2) ?_ ?_ j₀
        · intro i₀ x
          have hvec : ∀ z : Vrel (emb i₀),
              (fun i : Fin k => toSingle i (Function.update w (emb i₀) z (emb i))) =
              Function.update (fun i : Fin k => toSingle i (w (emb i))) i₀ (toSingle i₀ z) := by
            intro z; funext i
            by_cases hi : i = i₀
            · subst hi; simp
            · have hne : emb i ≠ emb i₀ := fun h => hi (Fin.castAdd_injective k 2 h)
              simp [Function.update_of_ne hi, Function.update_of_ne hne]
          change (toScalar 0 (Function.update w (emb i₀) (c • x) k0) *
              toScalar 1 (Function.update w (emb i₀) (c • x) k1)) •
              tprod K (fun i => toSingle i (Function.update w (emb i₀) (c • x) (emb i))) = _
          rw [Function.update_of_ne (hemb_ne_nat i₀ 0).symm,
            Function.update_of_ne (hemb_ne_nat i₀ 1).symm,
            Function.update_of_ne (hemb_ne_nat i₀ 0).symm,
            Function.update_of_ne (hemb_ne_nat i₀ 1).symm,
            hvec (c • x), hvec x, map_smul, MultilinearMap.map_update_smul, smul_comm]
        · intro r₀ x
          fin_cases r₀
          · have hvec : ∀ z : Vrel k0,
                (fun i : Fin k => toSingle i (Function.update w k0 z (emb i))) =
                (fun i : Fin k => toSingle i (w (emb i))) := fun z => by
              funext i; rw [Function.update_of_ne (hemb_ne_nat i 0)]
            change (toScalar 0 (Function.update w k0 (c • x) k0) *
                toScalar 1 (Function.update w k0 (c • x) k1)) •
                tprod K (fun i => toSingle i (Function.update w k0 (c • x) (emb i))) =
              c • (toScalar 0 (Function.update w k0 x k0) *
                toScalar 1 (Function.update w k0 x k1)) •
                tprod K (fun i => toSingle i (Function.update w k0 x (emb i)))
            rw [Function.update_self, Function.update_self,
              Function.update_of_ne hk01.symm, Function.update_of_ne hk01.symm,
              hvec, hvec, map_smul, smul_eq_mul, mul_assoc, smul_smul]
          · have hvec : ∀ z : Vrel k1,
                (fun i : Fin k => toSingle i (Function.update w k1 z (emb i))) =
                (fun i : Fin k => toSingle i (w (emb i))) := fun z => by
              funext i; rw [Function.update_of_ne (hemb_ne_nat i 1)]
            change (toScalar 0 (Function.update w k1 (c • x) k0) *
                toScalar 1 (Function.update w k1 (c • x) k1)) •
                tprod K (fun i => toSingle i (Function.update w k1 (c • x) (emb i))) =
              c • (toScalar 0 (Function.update w k1 x k0) *
                toScalar 1 (Function.update w k1 x k1)) •
                tprod K (fun i => toSingle i (Function.update w k1 x (emb i)))
            rw [Function.update_self, Function.update_self,
              Function.update_of_ne hk01, Function.update_of_ne hk01,
              hvec, hvec, map_smul, smul_eq_mul, mul_left_comm, smul_smul] }
  have hleft : PiTensorProduct.lift unrelM (PiTensorProduct.lift (relabelMultilinear K emb T) T.t) = T.t := by
    induction T.t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul, map_smul, PiTensorProduct.lift.tprod]
      change c • PiTensorProduct.lift unrelM
        (tprod K (s := Vrel) (fun j => tprod K (fun i : { i : Fin k // emb i = j } => v i.1))) =
        c • tprod K v
      rw [PiTensorProduct.lift.tprod]
      change c • ((toScalar 0 (tprod K (fun i : { i : Fin k // emb i = k0 } => v i.1)) *
          toScalar 1 (tprod K (fun i : { i : Fin k // emb i = k1 } => v i.1))) •
          tprod K (s := T.V) (fun i : Fin k =>
            toSingle i (tprod K (fun j : { j : Fin k // emb j = emb i } => v j.1)))) =
        c • tprod K v
      rw [htoScalar 0 v, htoScalar 1 v, mul_one, one_smul]
      congr 2; funext i; exact htoSingle i v
    | add x y ihx ihy =>
      rw [map_add, map_add, ihx, ihy]
  intro h0
  have h0' : PiTensorProduct.lift (relabelMultilinear K emb T) T.t = 0 := h0
  apply hT
  rw [← hleft, h0', map_zero]

/-- Dimension of edge `(u, v)` of capacity `q` at site `s`. -/
private def edgeDim {d : ℕ} (u v : Fin d) (q : ℕ) (s : Fin d) : ℕ :=
  if s = u ∨ s = v then q else 1

/-- Non-degenerate edge tensor (for `u ≠ v`) without a `dite` in the mode types. -/
@[reducible]
private def neEdgeObj (K : Type) [Field K] (d : ℕ) (u v : Fin d) (q : ℕ) :
    MME.TensorObj K d :=
  mkFinObj K (edgeDim u v q) <|
    ∑ a : Fin q,
      tprod K (s := finSpace K (edgeDim u v q)) fun s =>
        if hs : s = u ∨ s = v then
          Pi.single (⟨a.1, by simp only [edgeDim, if_pos hs]; exact a.2⟩ : Fin (edgeDim u v q s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [edgeDim, if_neg hs]; omega⟩ : Fin (edgeDim u v q s)) (1 : K)

private lemma neEdgeObj_eq_edgeObj (K : Type) [Field K] (d : ℕ) {u v : Fin d} (huv : u ≠ v)
    (q : ℕ) : neEdgeObj K d u v q = edgeObj K d u v q := by
  unfold edgeObj
  rw [dif_neg huv]
  rfl

private def edgeCoord {d : ℕ} (u v : Fin d) (q : ℕ) (s : Fin d) (a : Fin q) :
    Fin (edgeDim u v q s) :=
  if hs : s = u ∨ s = v then
    ⟨a.1, by simp only [edgeDim, if_pos hs]; exact a.2⟩
  else
    ⟨0, by simp only [edgeDim, if_neg hs]; omega⟩

private lemma neEdgeObj_t_eq (K : Type) [Field K] (d : ℕ) (u v : Fin d) (q : ℕ) :
    (neEdgeObj K d u v q).t =
      ∑ a : Fin q, tprod K (s := finSpace K (edgeDim u v q))
        (fun s => Pi.single (edgeCoord u v q s a) (1 : K)) := by
  unfold neEdgeObj edgeCoord
  dsimp only [mkFinObj]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; funext s; split_ifs <;> rfl

private lemma oneObj_t_ne_zero (K : Type) [Field K] (d : ℕ) :
    (MME.TensorObj.oneObj : MME.TensorObj K d).t ≠ 0 := by
  intro h0
  have h0' : tprod K (fun _ : Fin d => (1 : K)) = 0 := h0
  have h1 : (constantBaseRingEquiv (Fin d) K) (tprod K (fun _ : Fin d => (1 : K))) = 1 := by
    rw [constantBaseRingEquiv_tprod]
    simp
  rw [h0', map_zero] at h1
  exact zero_ne_one h1

private lemma neEdgeObj_t_ne_zero (K : Type) [Field K] (d : ℕ) (u v : Fin d) {q : ℕ}
    (hq : 0 < q) : (neEdgeObj K d u v q).t ≠ 0 := by
  intro h0
  let a₀ : Fin q := ⟨0, hq⟩
  let φ : PiTensorProduct K (finSpace K (edgeDim u v q)) →ₗ[K] K :=
    (constantBaseRingEquiv (Fin d) K).toLinearMap ∘ₗ
      PiTensorProduct.map (fun s => LinearMap.proj (edgeCoord u v q s a₀))
  have hval : φ (neEdgeObj K d u v q).t = 1 := by
    rw [neEdgeObj_t_eq, map_sum, Finset.sum_eq_single a₀]
    · simp only [φ, LinearMap.comp_apply, PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply,
        constantBaseRingEquiv_tprod, LinearMap.proj_apply, Pi.single_eq_same, Finset.prod_const_one]
    · intro a _ ha
      simp only [φ, LinearMap.comp_apply, PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply,
        constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ u)
      have hne : edgeCoord u v q u a ≠ edgeCoord u v q u a₀ := by
        intro heq
        apply ha
        have hv := congrArg Fin.val heq
        simp only [edgeCoord, true_or, ↓reduceDIte] at hv
        exact Fin.ext hv
      exact Pi.single_eq_of_ne (Ne.symm hne) 1
    · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
  have h0' : (neEdgeObj K d u v q).t = (0 : PiTensorProduct K (finSpace K (edgeDim u v q))) := h0
  rw [h0', map_zero] at hval
  exact zero_ne_one hval

private lemma kron_t_ne_zero {K : Type} [Field K] {d : ℕ}
    (A B : MME.TensorObj K d) (hA : A.t ≠ 0) (hB : B.t ≠ 0) :
    (MME.TensorObj.kron A B).t ≠ 0 := by
  let bA := fun s : Fin d => Module.Free.chooseBasis K (A.V s)
  let bB := fun s : Fin d => Module.Free.chooseBasis K (B.V s)
  let BA := Basis.piTensorProduct bA
  let BB := Basis.piTensorProduct bB
  have hexA : ∃ pA, BA.repr A.t pA ≠ 0 := by
    by_contra h; push Not at h
    exact hA (BA.repr.injective (Finsupp.ext h))
  have hexB : ∃ pB, BB.repr B.t pB ≠ 0 := by
    by_contra h; push Not at h
    exact hB (BB.repr.injective (Finsupp.ext h))
  obtain ⟨pA, hpA⟩ := hexA
  obtain ⟨pB, hpB⟩ := hexB
  let f : ∀ s : Fin d, (A.V s ⊗[K] B.V s) →ₗ[K] K := fun s =>
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => ((bA s).coord (pA s) a) * ((bB s).coord (pB s) b)
            map_add' := fun x y => by rw [map_add, mul_add]
            map_smul' := fun c x => by simp [mul_left_comm] }
        map_add' := fun x y => by apply LinearMap.ext; intro b; simp [add_mul]
        map_smul' := fun c x => by apply LinearMap.ext; intro b; simp [mul_assoc] }
  have hf_tmul : ∀ (s : Fin d) (a : A.V s) (b : B.V s),
      f s (a ⊗ₜ[K] b) = (bA s).coord (pA s) a * (bB s).coord (pB s) b := by
    intro s a b; simp [f]
  have hprod : ∀ (x : PiTensorProduct K A.V) (y : PiTensorProduct K B.V),
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map f (MME.interchange x y)) =
        BA.repr x pA * BB.repr y pB := by
    intro x y
    induction x using PiTensorProduct.induction_on with
    | smul_tprod ca va =>
      induction y using PiTensorProduct.induction_on with
      | smul_tprod cb vb =>
        have hint : MME.interchange (tprod K va) (tprod K vb) =
            tprod K (fun s => va s ⊗ₜ[K] vb s) := by
          unfold MME.interchange
          rw [PiTensorProduct.lift.tprod]
          show PiTensorProduct.lift (MME.interchangeInner va) (tprod K vb) = _
          rw [PiTensorProduct.lift.tprod]; rfl
        have hreprA : (BA.repr (ca • tprod K va)) pA = ca * ∏ x, ((bA x).repr (va x)) (pA x) := by
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          congr 1; exact Basis.piTensorProduct_repr_tprod_apply bA va pA
        have hreprB : (BB.repr (cb • tprod K vb)) pB = cb * ∏ x, ((bB x).repr (vb x)) (pB x) := by
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          congr 1; exact Basis.piTensorProduct_repr_tprod_apply bB vb pB
        rw [hreprA, hreprB]
        simp only [map_smul, LinearMap.smul_apply, hint, PiTensorProduct.map_tprod,
          constantBaseRingEquiv_tprod, hf_tmul, Finset.prod_mul_distrib,
          Module.Basis.coord_apply, smul_eq_mul]
        ring
      | add y₁ y₂ ih1 ih2 =>
        rw [map_add, map_add, map_add, ih1, ih2, map_add, Finsupp.coe_add, Pi.add_apply, mul_add]
    | add x₁ x₂ ih1 ih2 =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, ih1, ih2, map_add,
        Finsupp.coe_add, Pi.add_apply, add_mul]
  intro h0
  have hval := hprod A.t B.t
  have h0' : MME.interchange A.t B.t = 0 := h0
  rw [h0', map_zero, map_zero] at hval
  exact mul_ne_zero hpA hpB hval.symm

private lemma price_oneObj {K : Type} [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd) :
    P.eval (MME.TensorObj.oneObj : MME.TensorObj K d) = 0 := by
  have h1 := (price_basics.1 K hd P).2.2.2.2.2.1 1 Nat.zero_lt_one
  rw [Nat.cast_one, Real.log_one, mul_zero] at h1
  have hmono := (price_basics.1 K hd P).2.2.1
  have hne1 : (MME.TensorObj.oneObj : MME.TensorObj K d).t ≠ 0 := oneObj_t_ne_zero K d
  have hne2 : (MME.TensorObj.diagObj K d 1).t ≠ 0 := by
    intro h0
    have h0' : (∑ j : Fin 1, tprod K (fun _ : Fin d => (Pi.single j (1 : K) : Fin 1 → K))) = 0 := h0
    have hv : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun _ : Fin d => LinearMap.proj (0 : Fin 1))
          (∑ j : Fin 1, tprod K (fun _ : Fin d => (Pi.single j (1 : K) : Fin 1 → K)))) = 1 := by
      rw [Fin.sum_univ_one, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
      simp
    rw [h0', map_zero, map_zero] at hv
    exact zero_ne_one hv
  have hr1 : MME.TensorObj.Restrict (MME.TensorObj.oneObj : MME.TensorObj K d)
      (MME.TensorObj.diagObj K d 1) := by
    refine ⟨fun _ => LinearMap.proj (0 : Fin 1), ?_⟩
    show PiTensorProduct.map _ (∑ j : Fin 1, tprod K (fun _ : Fin d => Pi.single j (1 : K))) =
      tprod K (fun _ : Fin d => (1 : K))
    rw [Fin.sum_univ_one, PiTensorProduct.map_tprod]
    simp
  have hr2 : MME.TensorObj.Restrict (MME.TensorObj.diagObj K d 1)
      (MME.TensorObj.oneObj : MME.TensorObj K d) := by
    refine ⟨fun _ => LinearMap.single K (fun _ : Fin 1 => K) (0 : Fin 1), ?_⟩
    show PiTensorProduct.map _ (tprod K (fun _ : Fin d => (1 : K))) =
      ∑ j : Fin 1, tprod K (fun _ : Fin d => Pi.single j (1 : K))
    rw [Fin.sum_univ_one, PiTensorProduct.map_tprod]
    rfl
  linarith [hmono _ _ hr1 hne1, hmono _ _ hr2 hne2]

/-- Iterated Kronecker product of `m` non-degenerate edge tensors on `d` sites. -/
private def kronEdges (K : Type) [Field K] (d : ℕ) :
    ∀ {m : ℕ}, (Fin m → Fin d) → (Fin m → Fin d) → (Fin m → ℕ) → MME.TensorObj K d
  | 0, _, _, _ => MME.TensorObj.oneObj
  | m + 1, u, v, q =>
    MME.TensorObj.kron
      (kronEdges K d (fun r : Fin m => u r.castSucc) (fun r : Fin m => v r.castSucc)
        (fun r : Fin m => q r.castSucc))
      (neEdgeObj K d (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m)))

private lemma price_kronEdges {K : Type} [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd) :
    ∀ {m : ℕ} (u v : Fin m → Fin d) (q : Fin m → ℕ),
      (∀ r, u r ≠ v r) → (∀ r, 0 < q r) →
      (kronEdges K d u v q).t ≠ 0 ∧
      P.eval (kronEdges K d u v q) =
        ∑ r : Fin m, P.dist (u r) (v r) * Real.log (q r : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro u v q _ _
    unfold kronEdges
    exact ⟨oneObj_t_ne_zero K d, by simpa using price_oneObj hd P⟩
  | succ m ih =>
    intro u v q huv hq
    have hprev := ih (fun r => u r.castSucc) (fun r => v r.castSucc) (fun r => q r.castSucc)
      (fun r => huv r.castSucc) (fun r => hq r.castSucc)
    have hlast_ne : (neEdgeObj K d (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m))).t ≠ 0 :=
      neEdgeObj_t_ne_zero K d _ _ (hq (Fin.last m))
    have hkron_ne : (kronEdges K d u v q).t ≠ 0 := kron_t_ne_zero _ _ hprev.1 hlast_ne
    refine ⟨hkron_ne, ?_⟩
    unfold kronEdges
    rw [(price_basics.1 K hd P).2.2.2.1 _ _ hprev.1 hlast_ne, hprev.2,
      neEdgeObj_eq_edgeObj K d (huv (Fin.last m)) (q (Fin.last m)),
      (price_basics.2.2.1 K hd P).2.2.2.2.2 _ _ _ (hq (Fin.last m)),
      Fin.sum_univ_castSucc]

/-- Basis pure vector at site `s` in `(kronEdges K d u v q).V s`. -/
private def kronEdgeBasisVec (K : Type) [Field K] {d : ℕ} :
    ∀ {m : ℕ} (u v : Fin m → Fin d) (q : Fin m → ℕ) (s : Fin d)
      (_idx : ∀ r : Fin m, Fin (edgeDim (u r) (v r) (q r) s)),
      (kronEdges K d u v q).V s
  | 0, _, _, _, _, _ => (1 : K)
  | m + 1, u, v, q, s, idx =>
    kronEdgeBasisVec K (fun r : Fin m => u r.castSucc) (fun r : Fin m => v r.castSucc)
      (fun r : Fin m => q r.castSucc) s (fun r => idx r.castSucc) ⊗ₜ[K]
      (Pi.single (idx (Fin.last m)) (1 : K) : finSpace K (edgeDim (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m))) s)

private lemma exists_linearMap_on_kronEdgeBasisVec {K : Type} [Field K] {d : ℕ} :
    ∀ {m : ℕ} (u v : Fin m → Fin d) (q : Fin m → ℕ) (s : Fin d)
      (W : Type) [AddCommGroup W] [Module K W]
      (ψ : (∀ r : Fin m, Fin (edgeDim (u r) (v r) (q r) s)) → W),
      ∃ L : (kronEdges K d u v q).V s →ₗ[K] W,
        ∀ idx, L (kronEdgeBasisVec K u v q s idx) = ψ idx := by
  intro m
  induction m with
  | zero =>
    intro u v q s W _ _ ψ
    let L0 : K →ₗ[K] W :=
      { toFun := fun c => c • ψ (fun r => Fin.elim0 r)
        map_add' := fun x y => add_smul x y _
        map_smul' := fun c x => by simp [smul_smul] }
    refine ⟨L0, ?_⟩
    intro idx
    have hidx : idx = fun r => Fin.elim0 r := funext fun r => Fin.elim0 r
    rw [hidx]
    change (1 : K) • ψ (fun r => Fin.elim0 r) = ψ (fun r => Fin.elim0 r)
    rw [one_smul]
  | succ m ih =>
    intro u v q s W _ _ ψ
    let u' : Fin m → Fin d := fun r => u r.castSucc
    let v' : Fin m → Fin d := fun r => v r.castSucc
    let q' : Fin m → ℕ := fun r => q r.castSucc
    let dimL := edgeDim (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m)) s
    have hstep : ∀ c : Fin dimL,
        ∃ Lc : (kronEdges K d u' v' q').V s →ₗ[K] W,
          ∀ idx' : (∀ r : Fin m, Fin (edgeDim (u' r) (v' r) (q' r) s)),
            Lc (kronEdgeBasisVec K u' v' q' s idx') =
              ψ (Fin.snoc (α := fun r : Fin (m + 1) => Fin (edgeDim (u r) (v r) (q r) s)) idx' c) :=
      fun c => ih u' v' q' s W (fun idx' =>
        ψ (Fin.snoc (α := fun r : Fin (m + 1) => Fin (edgeDim (u r) (v r) (q r) s)) idx' c))
    choose Lc hLc using hstep
    let bilin : (kronEdges K d u' v' q').V s →ₗ[K] (Fin dimL → K) →ₗ[K] W :=
      { toFun := fun x =>
          { toFun := fun y => ∑ c : Fin dimL, y c • Lc c x
            map_add' := fun y₁ y₂ => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun c _ => add_smul _ _ _
            map_smul' := fun a y => by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun c _ => by simp [smul_smul] }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add,
            Finset.sum_add_distrib]
        map_smul' := fun a x => by
          apply LinearMap.ext; intro y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            smul_comm _ a, Finset.smul_sum, RingHom.id_apply] }
    refine ⟨TensorProduct.lift bilin, ?_⟩
    intro idx
    show TensorProduct.lift bilin
        (kronEdgeBasisVec K u' v' q' s (fun r => idx r.castSucc) ⊗ₜ[K]
          Pi.single (idx (Fin.last m)) (1 : K)) = ψ idx
    rw [TensorProduct.lift.tmul]
    dsimp only [bilin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (idx (Fin.last m))]
    · rw [Pi.single_eq_same, one_smul, hLc]
      congr 1; funext r
      refine Fin.lastCases ?_ ?_ r
      · simp
      · intro i; simp
    · intro c _ hc; rw [Pi.single_eq_of_ne hc, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma kronEdges_t_eq (K : Type) [Field K] (d : ℕ) :
    ∀ {m : ℕ} (u v : Fin m → Fin d) (q : Fin m → ℕ),
      (kronEdges K d u v q).t =
        ∑ a : (∀ r : Fin m, Fin (q r)),
          tprod K (s := (kronEdges K d u v q).V)
            (fun s => kronEdgeBasisVec K u v q s (fun r => edgeCoord (u r) (v r) (q r) s (a r))) := by
  intro m
  induction m with
  | zero =>
    intro u v q
    rw [Finset.sum_eq_single (fun r : Fin 0 => Fin.elim0 r)]
    · rfl
    · intro a _ ha; exact absurd (funext fun r => Fin.elim0 r) ha
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | succ m ih =>
    intro u v q
    let u' : Fin m → Fin d := fun r => u r.castSucc
    let v' : Fin m → Fin d := fun r => v r.castSucc
    let q' : Fin m → ℕ := fun r => q r.castSucc
    let Vnext : Fin d → Type := fun s =>
      (kronEdges K d u' v' q').V s ⊗[K]
        finSpace K (edgeDim (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m))) s
    change MME.interchange (kronEdges K d u' v' q').t
        (neEdgeObj K d (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m))).t =
      ∑ a : (∀ r : Fin (m + 1), Fin (q r)),
        tprod K (s := Vnext)
          (fun s =>
            kronEdgeBasisVec K u' v' q' s (fun r => edgeCoord (u' r) (v' r) (q' r) s (a r.castSucc)) ⊗ₜ[K]
              Pi.single (edgeCoord (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m)) s (a (Fin.last m))) (1 : K))
    rw [ih u' v' q', neEdgeObj_t_eq]
    rw [map_sum (MME.interchange (V := (kronEdges K d u' v' q').V)
      (W := finSpace K (edgeDim (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m)))))]
    rw [LinearMap.sum_apply]
    simp_rw [map_sum]
    have hint : ∀ (a' : ∀ r : Fin m, Fin (q' r)) (b : Fin (q (Fin.last m))),
        MME.interchange
          (tprod K (s := (kronEdges K d u' v' q').V)
            (fun s => kronEdgeBasisVec K u' v' q' s (fun r => edgeCoord (u' r) (v' r) (q' r) s (a' r))))
          (tprod K (s := finSpace K (edgeDim (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m))))
            (fun s => Pi.single (edgeCoord (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m)) s b) (1 : K))) =
        tprod K (s := Vnext)
          (fun s =>
            kronEdgeBasisVec K u' v' q' s
              (fun r => edgeCoord (u' r) (v' r) (q' r) s (Fin.snoc (α := fun r => Fin (q r)) a' b r.castSucc)) ⊗ₜ[K]
              Pi.single (edgeCoord (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m)) s
                (Fin.snoc (α := fun r => Fin (q r)) a' b (Fin.last m))) (1 : K)) := by
      intro a' b
      have h1 : MME.interchange
          (tprod K (s := (kronEdges K d u' v' q').V)
            (fun s => kronEdgeBasisVec K u' v' q' s (fun r => edgeCoord (u' r) (v' r) (q' r) s (a' r))))
          (tprod K (s := finSpace K (edgeDim (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m))))
            (fun s => Pi.single (edgeCoord (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m)) s b) (1 : K))) =
          tprod K (s := Vnext) (fun s =>
            kronEdgeBasisVec K u' v' q' s (fun r => edgeCoord (u' r) (v' r) (q' r) s (a' r)) ⊗ₜ[K]
              Pi.single (edgeCoord (u (Fin.last m)) (v (Fin.last m)) (q (Fin.last m)) s b) (1 : K)) := by
        unfold MME.interchange
        rw [PiTensorProduct.lift.tprod]
        show PiTensorProduct.lift (MME.interchangeInner _) (tprod K _) = _
        rw [PiTensorProduct.lift.tprod]; rfl
      rw [h1]
      congr 1; funext s
      simp [u', v', q']
    simp_rw [hint]
    rw [← Fintype.sum_prod_type']
    let eSnoc : ((∀ r : Fin m, Fin (q' r)) × Fin (q (Fin.last m))) ≃ (∀ r : Fin (m + 1), Fin (q r)) :=
      { toFun := fun p => Fin.snoc (α := fun r => Fin (q r)) p.1 p.2
        invFun := fun a => (fun r => a r.castSucc, a (Fin.last m))
        left_inv := fun ⟨a', b⟩ => by
          ext r
          · simp [q']
          · simp
        right_inv := fun a => by
          funext r
          refine Fin.lastCases ?_ ?_ r <;> simp }
    exact Fintype.sum_equiv eSnoc _ _ (fun _ => rfl)

private lemma restrict_kronEdges_of_factor {K : Type} [Field K] {d m : ℕ}
    (u v : Fin m → Fin d) (q : Fin m → ℕ) (T : MME.TensorObj K d)
    (φ : ∀ s : Fin d, (∀ r : Fin m, Fin (edgeDim (u r) (v r) (q r) s)) → T.V s)
    (hT : T.t = ∑ a : (∀ r : Fin m, Fin (q r)),
      tprod K (s := T.V) (fun s => φ s (fun r => edgeCoord (u r) (v r) (q r) s (a r)))) :
    MME.TensorObj.Restrict T (kronEdges K d u v q) := by
  have hex : ∀ s : Fin d, ∃ L : (kronEdges K d u v q).V s →ₗ[K] T.V s,
      ∀ idx, L (kronEdgeBasisVec K u v q s idx) = φ s idx :=
    fun s => exists_linearMap_on_kronEdgeBasisVec u v q s (T.V s) (φ s)
  choose L hL using hex
  refine ⟨L, ?_⟩
  rw [kronEdges_t_eq, map_sum, hT]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PiTensorProduct.map_tprod]
  congr 1; funext s; exact hL s _

/-- Cluster-fusion tensor `Θ_{α, e}` for partition `blk : Fin k → Fin s`, cluster values `p`,
local fusion maps `I_fusion`, and doubled-energy vectors `h`, `e`. -/
private def thetaTensor {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (h : Fin k → ℕ)
    (I_fusion : ∀ (j : Fin s) (ej : ℕ),
      ((i : { i : Fin k // blk i = j }) → StrictPart (h i.1)) → StrictPart ej → K)
    (e : Fin s → ℕ) : PiTensorProduct K (fun i : Fin k => StrictPart (h i) → K) :=
  ∑ I : ∀ i : Fin k, StrictPart (h i),
    (∑ E : ∀ j : Fin s, StrictPart (e j),
      pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
        ∏ j : Fin s, I_fusion j (e j) (fun i => I i.1) (E j)) •
    tprod K (s := fun i => StrictPart (h i) → K) (fun i => Pi.single (I i) (1 : K))

/-- **Two-node edge-tensor price bound for `Θ_{α, e}`:**
shipping only cluster `j₀`'s leg `V_{e_{j₀}/2}` from `o` to `z` gives
`H(Θ_{α, e}; x) ≤ d(o, z) log dim V_{e_{j₀}/2} + ∑_{i ∈ C} d(z, x_i) log dim V_{h_i/2}
  + ∑_{i ∉ C} d(o, x_i) log dim V_{h_i/2}`. -/
private lemma price_thetaTensor_le {K : Type} [Field K] (X : SpectralSpace K)
    {k s : ℕ} (hk : 1 < k) (x' : Fin k → X.carrier) (o z : X.carrier)
    (blk : Fin k → Fin s) (p : Fin s → K) (h : Fin k → ℕ)
    (I_fusion : ∀ (j : Fin s) (ej : ℕ),
      ((i : { i : Fin k // blk i = j }) → StrictPart (h i.1)) → StrictPart ej → K)
    (e : Fin s → ℕ) (j₀ : Fin s)
    (hne : thetaTensor blk p h I_fusion e ≠ 0) :
    (X.price hk x').eval (mkFintypeObj K (fun i => StrictPart (h i)) (thetaTensor blk p h I_fusion e)) ≤
      dist o z * Real.log (strictPartDim (e j₀) : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => blk i = j₀),
        dist z (x' i) * Real.log (strictPartDim (h i) : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => blk i ≠ j₀),
        dist o (x' i) * Real.log (strictPartDim (h i) : ℝ) := by
  -- Extract nonemptiness of `StrictPart (e j₀)` and `StrictPart (h i)` from `hne`
  have hI_nonempty : Nonempty (∀ i : Fin k, StrictPart (h i)) := by
    by_contra hne_I
    apply hne
    unfold thetaTensor
    have : IsEmpty (∀ i : Fin k, StrictPart (h i)) := not_nonempty_iff.mp hne_I
    simp
  have hE_nonempty : Nonempty (∀ j : Fin s, StrictPart (e j)) := by
    by_contra hne_E
    apply hne
    unfold thetaTensor
    have : IsEmpty (∀ j : Fin s, StrictPart (e j)) := not_nonempty_iff.mp hne_E
    simp
  have hq0_pos : 0 < strictPartDim (e j₀) := by
    obtain ⟨E₀⟩ := hE_nonempty
    have : Nonempty (StrictPart (e j₀)) := ⟨E₀ j₀⟩
    exact Fintype.card_pos
  have hqi_pos : ∀ i : Fin k, 0 < strictPartDim (h i) := by
    intro i
    obtain ⟨I₀⟩ := hI_nonempty
    have : Nonempty (StrictPart (h i)) := ⟨I₀ i⟩
    exact Fintype.card_pos
  -- Extended `(k + 2)`-site placement: first `k` sites `x'`, site `k` at `o`, site `k+1` at `z`
  let emb : Fin k → Fin (k + 2) := Fin.castAdd 2
  let o_site : Fin (k + 2) := ⟨k, by omega⟩
  let z_site : Fin (k + 2) := ⟨k + 1, by omega⟩
  let x_ext : Fin (k + 2) → X.carrier := fun idx =>
    if hlt : idx.1 < k then x' ⟨idx.1, hlt⟩
    else if idx.1 = k then o
    else z
  have hx_emb : x_ext ∘ emb = x' := by
    funext i; simp [x_ext, emb]
  have hx_o : x_ext o_site = o := by simp [x_ext, o_site]
  have hx_z : x_ext z_site = z := by simp [x_ext, z_site]
  have hk2 : 1 < k + 2 := by omega
  let P_ext := X.price hk2 x_ext
  let T_orig := mkFintypeObj K (fun i => StrictPart (h i)) (thetaTensor blk p h I_fusion e)
  let T_rel := relabelObj K emb T_orig
  have hT_rel_ne : T_rel.t ≠ 0 := relabelObj_castAdd2_t_ne_zero T_orig hne
  have hprice_eq : (X.price hk x').eval T_orig = P_ext.eval T_rel := by
    have := X.price_relabel hk hk2 emb x_ext T_orig hne
    rwa [hx_emb] at this
  -- Define `k + 1` edges: edge `0` is `(o_site, z_site, dim e j₀)`, edge `i.succ` is `(hub i, emb i, dim h i)`
  let hub : Fin k → Fin (k + 2) := fun i => if blk i = j₀ then z_site else o_site
  let u : Fin (k + 1) → Fin (k + 2) := Fin.cases o_site hub
  let v : Fin (k + 1) → Fin (k + 2) := Fin.cases z_site emb
  let q : Fin (k + 1) → ℕ := Fin.cases (strictPartDim (e j₀)) (fun i => strictPartDim (h i))
  have huv : ∀ r : Fin (k + 1), u r ≠ v r := by
    intro r
    refine Fin.cases ?_ ?_ r
    · intro heq; have := congrArg Fin.val heq; simp [u, v, o_site, z_site] at this
    · intro i heq
      have hv := congrArg Fin.val heq
      simp only [u, v, Fin.cases_succ, hub, emb, Fin.val_castAdd] at hv
      split_ifs at hv <;> simp [o_site, z_site] at hv <;> omega
  have hq_pos : ∀ r : Fin (k + 1), 0 < q r := by
    intro r; refine Fin.cases hq0_pos hqi_pos r
  -- Equivalence between `Fin (strictPartDim m)` and `StrictPart m`
  let eqE0 : Fin (strictPartDim (e j₀)) ≃ StrictPart (e j₀) :=
    (Fintype.equivFin (StrictPart (e j₀))).symm
  let eqHi : ∀ i : Fin k, Fin (strictPartDim (h i)) ≃ StrictPart (h i) :=
    fun i => (Fintype.equivFin (StrictPart (h i))).symm
  -- Helper extractors from site-local edge indices `idx`
  have hdim_o_0 : edgeDim (u 0) (v 0) (q 0) o_site = strictPartDim (e j₀) := by
    simp [edgeDim, u, v, q]
  have hdim_z_0 : edgeDim (u 0) (v 0) (q 0) z_site = strictPartDim (e j₀) := by
    simp [edgeDim, u, v, q]
  have hdim_o_out : ∀ i : Fin k, blk i ≠ j₀ →
      edgeDim (u i.succ) (v i.succ) (q i.succ) o_site = strictPartDim (h i) := by
    intro i hi; simp [edgeDim, u, v, q, hub, hi]
  have hdim_z_in : ∀ i : Fin k, blk i = j₀ →
      edgeDim (u i.succ) (v i.succ) (q i.succ) z_site = strictPartDim (h i) := by
    intro i hi; simp [edgeDim, u, v, q, hub, hi]
  have hdim_leaf : ∀ i : Fin k,
      edgeDim (u i.succ) (v i.succ) (q i.succ) (emb i) = strictPartDim (h i) := by
    intro i; simp [edgeDim, u, v, q]
  have hdim_leaf_eq : ∀ (i : Fin k) (s_idx : Fin (k + 2)), emb i = s_idx →
      edgeDim (u i.succ) (v i.succ) (q i.succ) s_idx = strictPartDim (h i) := by
    intro i s_idx hi; subst hi; exact hdim_leaf i
  let Vrel : Fin (k + 2) → Type :=
    fun s_idx => PiTensorProduct K (fun i : { i : Fin k // emb i = s_idx } => T_orig.V i.1)
  -- Empty fiber canonical unit vector at `o_site` and `z_site`
  let emptyVec (s_idx : Fin (k + 2)) (hs : k ≤ s_idx.1) : Vrel s_idx :=
    tprod K (s := fun i : { i : Fin k // emb i = s_idx } => T_orig.V i.1)
      (fun i => False.elim (by have := congrArg Fin.val i.2; simp [emb] at this; omega))
  -- Build per-site factor maps `φ`
  let φ : ∀ s_idx : Fin (k + 2),
      (∀ r : Fin (k + 1), Fin (edgeDim (u r) (v r) (q r) s_idx)) → Vrel s_idx :=
    fun s_idx idx =>
      if hlt : s_idx.1 < k then
        tprod K (s := fun i : { i : Fin k // emb i = s_idx } => T_orig.V i.1) fun i =>
          Pi.single (eqHi i.1 (Fin.cast (hdim_leaf_eq i.1 s_idx i.2) (idx i.1.succ))) (1 : K)
      else if ho : s_idx = o_site then
        let E0 : StrictPart (e j₀) := eqE0 (Fin.cast (by rw [ho]; exact hdim_o_0) (idx 0))
        let F_val : K :=
          ∑ E : { E : ∀ j : Fin s, StrictPart (e j) // E j₀ = E0 },
            pfaffianList (cauchyPairEntry p) (cauchyVerts E.1) *
              ∏ j : { j : Fin s // j ≠ j₀ },
                I_fusion j.1 (e j.1)
                  (fun i =>
                    have hne_j : blk i.1 ≠ j₀ := by rw [i.2]; exact j.2
                    eqHi i.1 (Fin.cast (by rw [ho]; exact hdim_o_out i.1 hne_j) (idx i.1.succ)))
                  (E.1 j.1)
        F_val • emptyVec s_idx (by omega)
      else
        have hz : s_idx = z_site := Fin.ext (by
          have hlt2 := s_idx.2
          have hne_k : s_idx.1 ≠ k := fun h => ho (Fin.ext h)
          simp [z_site]; omega)
        let E0 : StrictPart (e j₀) := eqE0 (Fin.cast (by rw [hz]; exact hdim_z_0) (idx 0))
        let G_val : K :=
          I_fusion j₀ (e j₀)
            (fun i => eqHi i.1 (Fin.cast (by rw [hz]; exact hdim_z_in i.1 i.2) (idx i.1.succ)))
            E0
        G_val • emptyVec s_idx (by omega)
  -- Verify `T_rel.t = ∑ a, tprod (fun s_idx => φ s_idx (edgeCoord ... a))`
  have hrestrict : MME.TensorObj.Restrict T_rel (kronEdges K (k + 2) u v q) := by
    refine restrict_kronEdges_of_factor u v q T_rel φ ?_
    let eSplit : ((∀ i : Fin k, StrictPart (h i)) × StrictPart (e j₀)) ≃
        (∀ r : Fin (k + 1), Fin (q r)) :=
      { toFun := fun ⟨I, E0⟩ =>
          Fin.cases (motive := fun r => Fin (q r)) (eqE0.symm E0) (fun i => (eqHi i).symm (I i))
        invFun := fun a => (fun i => eqHi i (a i.succ), eqE0 (a 0))
        left_inv := fun ⟨I, E0⟩ => by
          apply Prod.ext
          · funext i; exact (eqHi i).apply_symm_apply (I i)
          · exact eqE0.apply_symm_apply E0
        right_inv := fun a => by
          funext r
          refine Fin.cases ?_ ?_ r
          · exact eqE0.symm_apply_apply (a 0)
          · intro i; exact (eqHi i).symm_apply_apply (a i.succ) }
    rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
    change PiTensorProduct.lift (relabelMultilinear K emb T_orig) (thetaTensor blk p h I_fusion e) =
      ∑ I : ∀ i : Fin k, StrictPart (h i), ∑ E0 : StrictPart (e j₀),
        tprod K (s := Vrel)
          (fun s_idx => φ s_idx (fun r => edgeCoord (u r) (v r) (q r) s_idx (eSplit (I, E0) r)))
    unfold thetaTensor
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, PiTensorProduct.lift.tprod]
    dsimp only [relabelMultilinear]
    let baseVec : ∀ s_idx : Fin (k + 2), Vrel s_idx :=
      fun s_idx => tprod K (fun i : { i : Fin k // emb i = s_idx } => Pi.single (I i.1) (1 : K))
    have hterm : ∀ E0 : StrictPart (e j₀),
        tprod K (s := Vrel)
          (fun s_idx => φ s_idx (fun r => edgeCoord (u r) (v r) (q r) s_idx (eSplit (I, E0) r))) =
        ((∑ E : { E : ∀ j : Fin s, StrictPart (e j) // E j₀ = E0 },
            pfaffianList (cauchyPairEntry p) (cauchyVerts E.1) *
              ∏ j : { j : Fin s // j ≠ j₀ }, I_fusion j.1 (e j.1) (fun i => I i.1) (E.1 j.1)) *
          I_fusion j₀ (e j₀) (fun i => I i.1) E0) •
          tprod K (s := Vrel) baseVec := by
      intro E0
      let F_val : K :=
        ∑ E : { E : ∀ j : Fin s, StrictPart (e j) // E j₀ = E0 },
          pfaffianList (cauchyPairEntry p) (cauchyVerts E.1) *
            ∏ j : { j : Fin s // j ≠ j₀ }, I_fusion j.1 (e j.1) (fun i => I i.1) (E.1 j.1)
      let G_val : K := I_fusion j₀ (e j₀) (fun i => I i.1) E0
      have hvec_eq : (fun s_idx : Fin (k + 2) =>
          φ s_idx (fun r => edgeCoord (u r) (v r) (q r) s_idx (eSplit (I, E0) r))) =
          Function.update (Function.update baseVec o_site (F_val • baseVec o_site))
            z_site (G_val • baseVec z_site) := by
        funext s_idx
        by_cases hlt : s_idx.1 < k
        · have hne_o : s_idx ≠ o_site := by intro h; subst h; simp [o_site] at hlt
          have hne_z : s_idx ≠ z_site := by intro h; subst h; simp [z_site] at hlt
          rw [Function.update_of_ne hne_z, Function.update_of_ne hne_o]
          dsimp only [φ, baseVec]
          rw [dif_pos hlt]
          congr 1; funext ⟨i, hi⟩
          have hcoord : eqHi i (Fin.cast (hdim_leaf_eq i s_idx hi)
              (edgeCoord (u i.succ) (v i.succ) (q i.succ) s_idx (eSplit (I, E0) i.succ))) = I i := by
            subst hi
            have hcast : Fin.cast (hdim_leaf_eq i (emb i) rfl)
                (edgeCoord (u i.succ) (v i.succ) (q i.succ) (emb i) (eSplit (I, E0) i.succ)) =
                (eqHi i).symm (I i) := by
              apply Fin.ext
              change (edgeCoord (hub i) (emb i) (strictPartDim (h i)) (emb i)
                ((eqHi i).symm (I i))).1 = ((eqHi i).symm (I i)).1
              simp [edgeCoord]
            rw [hcast, Equiv.apply_symm_apply]
          rw [hcoord]
        · by_cases ho : s_idx = o_site
          · subst ho
            have hne_z : o_site ≠ z_site := by intro h; have := congrArg Fin.val h; simp [o_site, z_site] at this
            rw [Function.update_of_ne hne_z, Function.update_self]
            dsimp only [φ]
            rw [dif_neg hlt, dif_pos rfl]
            have hE0_eq : eqE0 (Fin.cast hdim_o_0
                (edgeCoord (u 0) (v 0) (q 0) o_site (eSplit (I, E0) 0))) = E0 := by
              have hcast : Fin.cast hdim_o_0
                  (edgeCoord (u 0) (v 0) (q 0) o_site (eSplit (I, E0) 0)) = eqE0.symm E0 := by
                apply Fin.ext
                change (edgeCoord o_site z_site (strictPartDim (e j₀)) o_site (eqE0.symm E0)).1 =
                  (eqE0.symm E0).1
                simp [edgeCoord]
              rw [hcast, Equiv.apply_symm_apply]
            have hIi_eq : ∀ (i : Fin k) (hi : blk i ≠ j₀),
                eqHi i (Fin.cast (hdim_o_out i hi)
                  (edgeCoord (u i.succ) (v i.succ) (q i.succ) o_site (eSplit (I, E0) i.succ))) = I i := by
              intro i hi
              have hcast : Fin.cast (hdim_o_out i hi)
                  (edgeCoord (u i.succ) (v i.succ) (q i.succ) o_site (eSplit (I, E0) i.succ)) =
                  (eqHi i).symm (I i) := by
                apply Fin.ext
                change (edgeCoord (hub i) (emb i) (strictPartDim (h i)) o_site ((eqHi i).symm (I i))).1 =
                  ((eqHi i).symm (I i)).1
                simp [edgeCoord, hub, hi]
              rw [hcast, Equiv.apply_symm_apply]
            have hbase_o : emptyVec o_site (by omega) = baseVec o_site := by
              show PiTensorProduct.tprod K _ = PiTensorProduct.tprod K _
              congr 1; funext ⟨i, hi⟩
              exfalso; have := congrArg Fin.val hi; simp [emb, o_site] at this; omega
            rw [hbase_o]
            congr 1
            simp only [F_val]
            have hsum_eq : ∀ (E0' : StrictPart (e j₀)) (hE : E0' = E0),
                (∑ E : { E : ∀ j : Fin s, StrictPart (e j) // E j₀ = E0' },
                  pfaffianList (cauchyPairEntry p) (cauchyVerts E.1) *
                    ∏ j : { j : Fin s // j ≠ j₀ },
                      I_fusion j.1 (e j.1)
                        (fun i =>
                          have hne_j : blk i.1 ≠ j₀ := by rw [i.2]; exact j.2
                          eqHi i.1 (Fin.cast (hdim_o_out i.1 hne_j)
                            (edgeCoord (u i.1.succ) (v i.1.succ) (q i.1.succ) o_site
                              (eSplit (I, E0) i.1.succ))))
                        (E.1 j.1)) =
                ∑ E : { E : ∀ j : Fin s, StrictPart (e j) // E j₀ = E0 },
                  pfaffianList (cauchyPairEntry p) (cauchyVerts E.1) *
                    ∏ j : { j : Fin s // j ≠ j₀ }, I_fusion j.1 (e j.1) (fun i => I i.1) (E.1 j.1) := by
              intro E0' hE; subst hE
              refine Finset.sum_congr rfl fun E _ => ?_
              congr 1
              refine Finset.prod_congr rfl fun j _ => ?_
              congr 1; funext i
              exact hIi_eq i.1 (by rw [i.2]; exact j.2)
            exact hsum_eq _ hE0_eq
          · have hz : s_idx = z_site := Fin.ext (by
              have hlt2 := s_idx.2
              have hne_k : s_idx.1 ≠ k := fun h => ho (Fin.ext h)
              simp [z_site]; omega)
            subst hz
            rw [Function.update_self]
            dsimp only [φ]
            rw [dif_neg hlt, dif_neg ho]
            have hE0_eq : eqE0 (Fin.cast hdim_z_0
                (edgeCoord (u 0) (v 0) (q 0) z_site (eSplit (I, E0) 0))) = E0 := by
              have hcast : Fin.cast hdim_z_0
                  (edgeCoord (u 0) (v 0) (q 0) z_site (eSplit (I, E0) 0)) = eqE0.symm E0 := by
                apply Fin.ext
                change (edgeCoord o_site z_site (strictPartDim (e j₀)) z_site (eqE0.symm E0)).1 =
                  (eqE0.symm E0).1
                simp [edgeCoord]
              rw [hcast, Equiv.apply_symm_apply]
            have hIi_eq : ∀ (i : Fin k) (hi : blk i = j₀),
                eqHi i (Fin.cast (hdim_z_in i hi)
                  (edgeCoord (u i.succ) (v i.succ) (q i.succ) z_site (eSplit (I, E0) i.succ))) = I i := by
              intro i hi
              have hcast : Fin.cast (hdim_z_in i hi)
                  (edgeCoord (u i.succ) (v i.succ) (q i.succ) z_site (eSplit (I, E0) i.succ)) =
                  (eqHi i).symm (I i) := by
                apply Fin.ext
                change (edgeCoord (hub i) (emb i) (strictPartDim (h i)) z_site ((eqHi i).symm (I i))).1 =
                  ((eqHi i).symm (I i)).1
                simp [edgeCoord, hub, hi]
              rw [hcast, Equiv.apply_symm_apply]
            have hbase_z : emptyVec z_site (by omega) = baseVec z_site := by
              show PiTensorProduct.tprod K _ = PiTensorProduct.tprod K _
              congr 1; funext ⟨i, hi⟩
              exfalso; have := congrArg Fin.val hi; simp [emb, z_site] at this; omega
            rw [hbase_z]
            congr 1
            simp only [G_val, hE0_eq]
            congr 1; funext i
            exact hIi_eq i.1 i.2
      rw [hvec_eq, MultilinearMap.map_update_smul]
      have hupd : Function.update (Function.update baseVec o_site (F_val • baseVec o_site))
          z_site (baseVec z_site) =
          Function.update baseVec o_site (F_val • baseVec o_site) := by
        funext s_idx
        by_cases hsz : s_idx = z_site
        · subst hsz
          have hzo : z_site ≠ o_site := by intro h; have := congrArg Fin.val h; simp [o_site, z_site] at this
          rw [Function.update_self, Function.update_of_ne hzo]
        · rw [Function.update_of_ne hsz]
      rw [hupd, MultilinearMap.map_update_smul, Function.update_eq_self, smul_smul, mul_comm G_val F_val]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    have hsplit_E :
        (∑ E : ∀ j : Fin s, StrictPart (e j),
          pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
            ∏ j : Fin s, I_fusion j (e j) (fun i => I i.1) (E j)) =
        ∑ E0 : StrictPart (e j₀),
          (∑ E : { E : ∀ j : Fin s, StrictPart (e j) // E j₀ = E0 },
            pfaffianList (cauchyPairEntry p) (cauchyVerts E.1) *
              ∏ j : { j : Fin s // j ≠ j₀ }, I_fusion j.1 (e j.1) (fun i => I i.1) (E.1 j.1)) *
          I_fusion j₀ (e j₀) (fun i => I i.1) E0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun E : ∀ j : Fin s, StrictPart (e j) => E j₀)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun E0 _ => ?_
      rw [Finset.sum_mul]
      let eSub : { E : ∀ j : Fin s, StrictPart (e j) // E j₀ = E0 } ≃
          { E ∈ (Finset.univ : Finset (∀ j : Fin s, StrictPart (e j))) | E j₀ = E0 } :=
        { toFun := fun E => ⟨E.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, E.2⟩⟩
          invFun := fun E => ⟨E.1, (Finset.mem_filter.mp E.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.sum_coe_sort]
      symm
      refine Fintype.sum_equiv eSub _ _ fun E => ?_
      have hprod_j0 : (∏ j : Fin s, I_fusion j (e j) (fun i => I i.1) (E.1 j)) =
          I_fusion j₀ (e j₀) (fun i => I i.1) E0 *
            ∏ j : { j : Fin s // j ≠ j₀ }, I_fusion j.1 (e j.1) (fun i => I i.1) (E.1 j.1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), E.2]
        congr 1
        let eEr : { j : Fin s // j ≠ j₀ } ≃ { j ∈ (Finset.univ : Finset (Fin s)) | j ≠ j₀ } :=
          { toFun := fun j => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
            invFun := fun j => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have her : (Finset.univ : Finset (Fin s)).erase j₀ =
            Finset.univ.filter (fun j : Fin s => j ≠ j₀) := by
          ext j; simp
        rw [her, ← Finset.prod_coe_sort]
        symm
        exact Fintype.prod_equiv eEr _ _ (fun _ => rfl)
      simp only [eSub, Equiv.coe_fn_mk, hprod_j0]
      ring
    exact hsplit_E
  -- Apply price monotonicity and `price_kronEdges`
  have hle : P_ext.eval T_rel ≤ P_ext.eval (kronEdges K (k + 2) u v q) :=
    (price_basics.1 K hk2 P_ext).2.2.1 T_rel _ hrestrict hT_rel_ne
  have hval := (price_kronEdges hk2 P_ext u v q huv hq_pos).2
  rw [hprice_eq]
  refine le_trans hle (le_of_eq ?_)
  rw [hval, Fin.sum_univ_succ]
  have hdist0 : P_ext.dist (u 0) (v 0) = dist o z := by
    have := X.price_edge hk2 x_ext o_site z_site
    simpa [P_ext, u, v, hx_o, hx_z] using this
  rw [hdist0]
  have hq0 : q 0 = strictPartDim (e j₀) := rfl
  rw [hq0]
  have hsum_split :
      (∑ i : Fin k, P_ext.dist (u i.succ) (v i.succ) * Real.log (q i.succ : ℝ)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => blk i = j₀),
        dist z (x' i) * Real.log (strictPartDim (h i) : ℝ)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => blk i ≠ j₀),
        dist o (x' i) * Real.log (strictPartDim (h i) : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => blk i = j₀)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hbi : blk i = j₀ := (Finset.mem_filter.mp hi).2
      have hxi : x_ext (emb i) = x' i := congrFun hx_emb i
      have hd_eq : P_ext.dist (u i.succ) (v i.succ) = dist z (x' i) := by
        have := X.price_edge hk2 x_ext z_site (emb i)
        simpa [P_ext, u, v, hub, hbi, hx_z, hxi] using this
      rw [hd_eq]; rfl
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hbi : blk i ≠ j₀ := (Finset.mem_filter.mp hi).2
      have hxi : x_ext (emb i) = x' i := congrFun hx_emb i
      have hd_eq : P_ext.dist (u i.succ) (v i.succ) = dist o (x' i) := by
        have := X.price_edge hk2 x_ext o_site (emb i)
        simpa [P_ext, u, v, hub, hbi, hx_o, hxi] using this
      rw [hd_eq]; rfl
  rw [hsum_split, add_assoc]

/-! ## Section 7: `ℙ¹` order-sum bound, finite-`N` cluster bounds, and limit argument -/

private lemma lambdaConst_pos : 0 < lambdaConst :=
  div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))

private lemma normWidth_nonneg (N m : ℕ) : 0 ≤ normWidth N m :=
  div_nonneg (mul_nonneg (le_of_lt lambdaConst_pos) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

private lemma normWidth_sq (N m : ℕ) :
    normWidth N m ^ 2 = lambdaConst ^ 2 / (2 * (N : ℝ) ^ 2) * (m : ℝ) := by
  unfold normWidth
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)]
  ring

private lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt (le_of_lt hx)]
    rw [Real.log_pow]
    push_cast; rfl
  linarith

private lemma even_sum_of_cauchyTensorObj_ne_zero {K : Type} [Field K] {k : ℕ}
    {z : Fin k → K} {h : Fin k → ℕ} (hne : (cauchyTensorObj K z h).t ≠ 0) :
    (∑ i : Fin k, h i) % 2 = 0 := by
  have hex : ∃ I : ∀ i : Fin k, StrictPart (h i),
      pfaffianList (cauchyPairEntry z) (cauchyVerts I) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    change (∑ I : ∀ i : Fin k, StrictPart (h i),
      pfaffianList (cauchyPairEntry z) (cauchyVerts I) •
        tprod K (s := fun s => StrictPart (h s) → K) (fun s => Pi.single (I s) (1 : K))) = 0
    exact Finset.sum_eq_zero fun I _ => by rw [hall I, zero_smul]
  obtain ⟨I, hI⟩ := hex
  have heven_len : (cauchyVerts I).length % 2 = 0 := by
    by_contra hodd
    exact hI (pfaffianList_eq_zero_of_odd _ _ _ rfl (by omega))
  rw [← listWeight_cauchyVerts I, listWeight_mod_two]
  exact heven_len

/-- Distinct projection values of `pt : Fin k → K × K` in direction `α : Option K`. -/
private def dirVals {K : Type} [Field K] {k : ℕ} (pt : Fin k → K × K) (α : Option K) : Finset K :=
  Finset.univ.image (fun i : Fin k => projDir α (pt i))

private def dirNumFibres {K : Type} [Field K] {k : ℕ} (pt : Fin k → K × K) (α : Option K) : ℕ :=
  (dirVals pt α).card

private def dirValEquiv {K : Type} [Field K] {k : ℕ} (pt : Fin k → K × K) (α : Option K) :
    Fin (dirNumFibres pt α) ≃ dirVals pt α :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (dirVals pt α))).symm

private def dirP {K : Type} [Field K] {k : ℕ} (pt : Fin k → K × K) (α : Option K) :
    Fin (dirNumFibres pt α) → K :=
  fun j => (dirValEquiv pt α j).1

private def dirBlk {K : Type} [Field K] {k : ℕ} (pt : Fin k → K × K) (α : Option K) :
    Fin k → Fin (dirNumFibres pt α) :=
  fun i => (dirValEquiv pt α).symm
    ⟨projDir α (pt i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

private def dirOff {K : Type} [Field K] {k : ℕ} (pt : Fin k → K × K) (α : Option K) :
    Fin k → K :=
  match α with
  | none => fun i => (pt i).2
  | some _ => fun i => (pt i).1

private lemma dirNumFibres_le {K : Type} [Field K] {k : ℕ} (pt : Fin k → K × K) (α : Option K) :
    dirNumFibres pt α ≤ k := by
  unfold dirNumFibres dirVals
  calc (Finset.univ.image (fun i : Fin k => projDir α (pt i))).card
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

private lemma dirP_injective {K : Type} [Field K] {k : ℕ} (pt : Fin k → K × K) (α : Option K) :
    Function.Injective (dirP pt α) := by
  intro j₁ j₂ h
  exact (dirValEquiv pt α).injective (Subtype.ext h)

private lemma dirP_dirBlk {K : Type} [Field K] {k : ℕ} (pt : Fin k → K × K) (α : Option K)
    (i : Fin k) : dirP pt α (dirBlk pt α i) = projDir α (pt i) := by
  unfold dirP dirBlk
  rw [Equiv.apply_symm_apply]

private lemma dirOff_distinct {K : Type} [Field K] {k : ℕ} {pt : Fin k → K × K}
    (hpt : Function.Injective pt) (α : Option K) :
    ∀ i i' : Fin k, dirBlk pt α i = dirBlk pt α i' → i ≠ i' → dirOff pt α i ≠ dirOff pt α i' := by
  intro i i' hblk hne hoff
  have hproj : projDir α (pt i) = projDir α (pt i') := by
    rw [← dirP_dirBlk pt α i, ← dirP_dirBlk pt α i', hblk]
  apply hne
  apply hpt
  cases α with
  | none =>
    exact Prod.ext hproj hoff
  | some a =>
    simp only [projDir] at hproj
    simp only [dirOff] at hoff
    have h2 : (pt i).2 = (pt i').2 := by rw [hoff] at hproj; exact add_left_cancel hproj
    exact Prod.ext hoff h2

private lemma sum_fibres_eq_sum_dirNumFibres {K : Type} [Field K] {k : ℕ}
    {pt : Fin k → K × K} {S : Finset (K × K)} (hS_img : S = Finset.univ.image pt)
    (α : Option K) (g : Finset (K × K) → ℝ) :
    ∑ C ∈ fibres S α, g C =
      ∑ j : Fin (dirNumFibres pt α),
        g ((Finset.univ.filter (fun i : Fin k => dirBlk pt α i = j)).image pt) := by
  symm
  refine Finset.sum_bij
    (fun j _ => (Finset.univ.filter (fun i : Fin k => dirBlk pt α i = j)).image pt) ?_ ?_ ?_ ?_
  · intro j _
    have hmem : dirP pt α j ∈ dirVals pt α := (dirValEquiv pt α j).2
    rcases Finset.mem_image.mp hmem with ⟨i₀, _, hi₀⟩
    refine Finset.mem_image.mpr ⟨pt i₀, hS_img ▸ Finset.mem_image_of_mem pt (Finset.mem_univ i₀), ?_⟩
    ext p
    simp only [fibreOf, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hS_img]
    constructor
    · rintro ⟨⟨i, rfl⟩, hproj⟩
      refine ⟨i, ?_, rfl⟩
      apply dirP_injective pt α
      rw [dirP_dirBlk, hproj, hi₀]
    · rintro ⟨i, hblk, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [← dirP_dirBlk pt α i, hblk, hi₀]
  · intro j₁ _ j₂ _ heq
    have hmem1 : dirP pt α j₁ ∈ dirVals pt α := (dirValEquiv pt α j₁).2
    rcases Finset.mem_image.mp hmem1 with ⟨i₁, _, hi₁⟩
    have hblk1 : dirBlk pt α i₁ = j₁ := dirP_injective pt α (by rw [dirP_dirBlk, hi₁])
    have hp1 : pt i₁ ∈ (Finset.univ.filter (fun i : Fin k => dirBlk pt α i = j₁)).image pt :=
      Finset.mem_image_of_mem pt (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hblk1⟩)
    rw [heq] at hp1
    rcases Finset.mem_image.mp hp1 with ⟨i₂, hi₂, hpt_eq⟩
    have hblk2 : dirBlk pt α i₂ = j₂ := (Finset.mem_filter.mp hi₂).2
    apply dirP_injective pt α
    rw [← hblk1, ← hblk2, dirP_dirBlk, dirP_dirBlk, hpt_eq]
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨p, hp, rfl⟩
    rw [hS_img] at hp
    rcases Finset.mem_image.mp hp with ⟨i₀, _, rfl⟩
    refine ⟨dirBlk pt α i₀, Finset.mem_univ _, ?_⟩
    ext q
    simp only [fibreOf, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hS_img]
    constructor
    · rintro ⟨i, hblk, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [← dirP_dirBlk pt α i, ← dirP_dirBlk pt α i₀, hblk]
    · rintro ⟨⟨i, rfl⟩, hproj⟩
      refine ⟨i, ?_, rfl⟩
      apply dirP_injective pt α
      rw [dirP_dirBlk, dirP_dirBlk, hproj]
  · intro _ _; rfl

private lemma finite_slope_order_eq {K : Type} [Field K] (a : K) (M₀ : ℕ)
    {f : RatFunc K} (hf : f ≠ 0) (P Q : Polynomial K) (S : PowerSeries K)
    (hQ0 : Q.eval 0 ≠ 0)
    (hrat : algebraMap (Polynomial K) (RatFunc K) P =
      algebraMap (Polynomial K) (RatFunc K) Q * (RatFunc.X : RatFunc K) ^ M₀ * shiftRatFunc a f)
    (hPS : (P : PowerSeries K) = (Q : PowerSeries K) * S) :
    ∃ n : ℕ, PowerSeries.coeff n S ≠ 0 ∧
      n + f.denom.rootMultiplicity a = M₀ + f.num.rootMultiplicity a := by
  have hnum_ne : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hden_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hcomp_ne : ∀ g : Polynomial K, g ≠ 0 → g.comp (Polynomial.C a + Polynomial.X) ≠ 0 := by
    intro g hg h0
    apply hg
    have hback := congrArg (fun q : Polynomial K => q.comp (Polynomial.C (-a) + Polynomial.X)) h0
    simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.zero_comp] at hback
    have hid : Polynomial.C a + (Polynomial.C (-a) + Polynomial.X) = Polynomial.X := by
      rw [← add_assoc, ← Polynomial.C_add, add_neg_cancel, Polynomial.C_0, zero_add]
    simpa [hid] using hback
  have hnumc_ne : f.num.comp (Polynomial.C a + Polynomial.X) ≠ 0 := hcomp_ne _ hnum_ne
  have hdenc_ne : f.denom.comp (Polynomial.C a + Polynomial.X) ≠ 0 := hcomp_ne _ hden_ne
  have hQ_ne : Q ≠ 0 := fun h => hQ0 (by simp [h])
  have hshift_f : shiftRatFunc a f =
      algebraMap (Polynomial K) (RatFunc K) (f.num.comp (Polynomial.C a + Polynomial.X)) /
      algebraMap (Polynomial K) (RatFunc K) (f.denom.comp (Polynomial.C a + Polynomial.X)) := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [map_div₀, shiftRatFunc_algebraMap, shiftRatFunc_algebraMap]
  have hpoly : P * f.denom.comp (Polynomial.C a + Polynomial.X) =
      Q * Polynomial.X ^ M₀ * f.num.comp (Polynomial.C a + Polynomial.X) := by
    apply RatFunc.algebraMap_injective K
    have hden_rat : algebraMap (Polynomial K) (RatFunc K)
        (f.denom.comp (Polynomial.C a + Polynomial.X)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hdenc_ne
    rw [map_mul, hrat, hshift_f, map_mul, map_mul, map_pow, RatFunc.algebraMap_X]
    rw [mul_assoc, div_mul_cancel₀ _ hden_rat]
  have hRHS_ne : Q * Polynomial.X ^ M₀ * f.num.comp (Polynomial.C a + Polynomial.X) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hQ_ne (pow_ne_zero M₀ Polynomial.X_ne_zero)) hnumc_ne
  have hP_ne : P ≠ 0 := fun h => hRHS_ne (by rw [← hpoly, h, zero_mul])
  have hS_ne : S ≠ 0 := by
    intro hS0
    apply hP_ne
    have hP0 : (P : PowerSeries K) = 0 := by rw [hPS, hS0, mul_zero]
    ext m
    have := congrArg (PowerSeries.coeff m) hP0
    simpa [Polynomial.coeff_coe] using this
  have hex : ∃ n : ℕ, PowerSeries.coeff n S ≠ 0 := by
    by_contra hall; push Not at hall
    exact hS_ne (PowerSeries.ext fun m => by simp [hall m])
  let n : ℕ := Nat.find hex
  have hn_ne : PowerSeries.coeff n S ≠ 0 := Nat.find_spec hex
  have hn_min : ∀ m < n, PowerSeries.coeff m S = 0 := fun m hm => by
    by_contra hne; exact Nat.find_min hex hm hne
  have hP_mult : P.rootMultiplicity 0 = n :=
    (rootMultiplicity_zero_of_powerSeries P Q S n hQ0 hPS hn_min hn_ne).2
  have hLHS_ne : P * f.denom.comp (Polynomial.C a + Polynomial.X) ≠ 0 :=
    mul_ne_zero hP_ne hdenc_ne
  have hcomp_mult : ∀ g : Polynomial K,
      (g.comp (Polynomial.C a + Polynomial.X)).rootMultiplicity 0 = g.rootMultiplicity a := by
    intro g
    have hlin : Polynomial.C a + Polynomial.X = Polynomial.C (1 : K) * Polynomial.X + Polynomial.C a := by
      simp [add_comm]
    rw [hlin, Polynomial.rootMultiplicity_comp_C_mul_X_add_C g 1 a 0 isUnit_one]
    simp
  have hX_mult : (Polynomial.X ^ M₀ : Polynomial K).rootMultiplicity 0 = M₀ := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) M₀
  have hQ_mult : Q.rootMultiplicity 0 = 0 := Polynomial.rootMultiplicity_eq_zero hQ0
  have hmul_eq := congrArg (Polynomial.rootMultiplicity 0) hpoly
  rw [Polynomial.rootMultiplicity_mul hLHS_ne,
    Polynomial.rootMultiplicity_mul hRHS_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hQ_ne (pow_ne_zero M₀ Polynomial.X_ne_zero)),
    hP_mult, hQ_mult, hX_mult, hcomp_mult, hcomp_mult, zero_add] at hmul_eq
  exact ⟨n, hn_ne, hmul_eq⟩

private lemma inf_slope_order_eq {K : Type} [Field K]
    {f : RatFunc K} (hf : f ≠ 0) (P Q : Polynomial K) (S : PowerSeries K)
    (hQ0 : Q.eval 0 ≠ 0)
    (hrat : algebraMap (Polynomial K) (RatFunc K) P =
      algebraMap (Polynomial K) (RatFunc K) Q * invRatFunc f)
    (hPS : (P : PowerSeries K) = (Q : PowerSeries K) * S) :
    ∃ n : ℕ, PowerSeries.coeff n S ≠ 0 ∧ n + f.num.natDegree = f.denom.natDegree := by
  have hnum_ne : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hden_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hQ_ne : Q ≠ 0 := fun h => hQ0 (by simp [h])
  have hnum_rev_0 : f.num.reverse.eval 0 ≠ 0 := by
    rw [reverse_eval_zero]; exact Polynomial.leadingCoeff_ne_zero.mpr hnum_ne
  have hden_rev_0 : f.denom.reverse.eval 0 ≠ 0 := by
    rw [reverse_eval_zero]; exact Polynomial.leadingCoeff_ne_zero.mpr hden_ne
  have hnum_rev_ne : f.num.reverse ≠ 0 := fun h => hnum_rev_0 (by simp [h])
  have hden_rev_ne : f.denom.reverse ≠ 0 := fun h => hden_rev_0 (by simp [h])
  have hinv_num : (RatFunc.X : RatFunc K) ^ f.num.natDegree *
      invRatFunc (algebraMap (Polynomial K) (RatFunc K) f.num) =
      algebraMap (Polynomial K) (RatFunc K) f.num.reverse := by
    rw [invRatFunc_algebraMap]; exact X_pow_mul_eval₂_inv f.num
  have hinv_den : (RatFunc.X : RatFunc K) ^ f.denom.natDegree *
      invRatFunc (algebraMap (Polynomial K) (RatFunc K) f.denom) =
      algebraMap (Polynomial K) (RatFunc K) f.denom.reverse := by
    rw [invRatFunc_algebraMap]; exact X_pow_mul_eval₂_inv f.denom
  have hpoly : P * Polynomial.X ^ f.num.natDegree * f.denom.reverse =
      Q * Polynomial.X ^ f.denom.natDegree * f.num.reverse := by
    apply RatFunc.algebraMap_injective K
    have hinv_den_ne : invRatFunc (algebraMap (Polynomial K) (RatFunc K) f.denom) ≠ 0 := by
      intro h0
      have := hinv_den
      rw [h0, mul_zero] at this
      exact RatFunc.algebraMap_ne_zero hden_rev_ne this.symm
    have hinv_f : invRatFunc f =
        invRatFunc (algebraMap (Polynomial K) (RatFunc K) f.num) /
        invRatFunc (algebraMap (Polynomial K) (RatFunc K) f.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [map_div₀]
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]
    rw [hrat, hinv_f, ← hinv_den, ← hinv_num]
    field_simp [hinv_den_ne]
  have hRHS_ne : Q * Polynomial.X ^ f.denom.natDegree * f.num.reverse ≠ 0 :=
    mul_ne_zero (mul_ne_zero hQ_ne (pow_ne_zero _ Polynomial.X_ne_zero)) hnum_rev_ne
  have hP_ne : P ≠ 0 := fun h => hRHS_ne (by rw [← hpoly, h, zero_mul, zero_mul])
  have hS_ne : S ≠ 0 := by
    intro hS0
    apply hP_ne
    have hP0 : (P : PowerSeries K) = 0 := by rw [hPS, hS0, mul_zero]
    ext m
    have := congrArg (PowerSeries.coeff m) hP0
    simpa [Polynomial.coeff_coe] using this
  have hex : ∃ n : ℕ, PowerSeries.coeff n S ≠ 0 := by
    by_contra hall; push Not at hall
    exact hS_ne (PowerSeries.ext fun m => by simp [hall m])
  let n : ℕ := Nat.find hex
  have hn_ne : PowerSeries.coeff n S ≠ 0 := Nat.find_spec hex
  have hn_min : ∀ m < n, PowerSeries.coeff m S = 0 := fun m hm => by
    by_contra hne; exact Nat.find_min hex hm hne
  have hP_mult : P.rootMultiplicity 0 = n :=
    (rootMultiplicity_zero_of_powerSeries P Q S n hQ0 hPS hn_min hn_ne).2
  have hLHS_ne : P * Polynomial.X ^ f.num.natDegree * f.denom.reverse ≠ 0 :=
    mul_ne_zero (mul_ne_zero hP_ne (pow_ne_zero _ Polynomial.X_ne_zero)) hden_rev_ne
  have hmul_eq := congrArg (Polynomial.rootMultiplicity 0) hpoly
  rw [Polynomial.rootMultiplicity_mul hLHS_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hP_ne (pow_ne_zero _ Polynomial.X_ne_zero)),
    Polynomial.rootMultiplicity_mul hRHS_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hQ_ne (pow_ne_zero _ Polynomial.X_ne_zero)),
    hP_mult, Polynomial.rootMultiplicity_eq_zero hQ0,
    Polynomial.rootMultiplicity_eq_zero hden_rev_0,
    Polynomial.rootMultiplicity_eq_zero hnum_rev_0] at hmul_eq
  have hXn : (Polynomial.X ^ f.num.natDegree : Polynomial K).rootMultiplicity 0 = f.num.natDegree := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) f.num.natDegree
  have hXd : (Polynomial.X ^ f.denom.natDegree : Polynomial K).rootMultiplicity 0 = f.denom.natDegree := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) f.denom.natDegree
  rw [hXn, hXd] at hmul_eq
  exact ⟨n, hn_ne, by omega⟩

/-- **Single-`N` cluster-fusion selection and price inequality:**
for any `N ≥ 1`, any `s₀ ∉ finSlopes S`, and any `h : Fin k → ℕ` with `C(h; z(s₀)) ≠ 0`,
there exist cluster doubled-energies `e α : Fin (dirNumFibres pt α) → ℕ` for all `α ∈ allDirs S`
obeying both the total-energy bound `∑ α, ∑ j, e α j ≤ |finSlopes S| * ∑ i, h i` and the
directional shipping upper bound against `H(C(h; z(s₀)); x') - δ_N`. -/
private lemma single_N_cluster_bounds {K : Type} [Field K] [IsAlgClosed K]
    (X : SpectralSpace K) [SquaredMidpointSpace X.carrier]
    {k : ℕ} (hk : 1 < k) (S : Finset (K × K))
    (pt : Fin k → K × K) (hpt : Function.Injective pt) (hS_img : S = Finset.univ.image pt)
    (x' : Fin k → X.carrier) (o : X.carrier)
    (s₀ : K) (hs₀ : s₀ ∉ finSlopes S)
    (N : ℕ) (hN : 1 ≤ N) (h : Fin k → ℕ)
    (hT_ne : (cauchyTensorObj K (fun i => (pt i).1 * s₀ + (pt i).2) h).t ≠ 0) :
    let B_max : ℕ := (finSlopes S).card * (∑ i : Fin k, h i)
    let M_bound : ℕ := (allDirs S).card * (B_max + 1) ^ k
    let δ : ℝ := (X.price hk x').scale * Real.log (M_bound : ℝ) + 1
    ∃ e : ∀ α : { α : Option K // α ∈ allDirs S }, Fin (dirNumFibres pt α.1) → ℕ,
      (∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1), e α j ≤ B_max) ∧
      ∀ (α : { α : Option K // α ∈ allDirs S }) (j₀ : Fin (dirNumFibres pt α.1))
        (y : X.carrier) (_hy : y ≠ o) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        (X.price hk x').eval (cauchyTensorObj K (fun i => (pt i).1 * s₀ + (pt i).2) h) - δ ≤
          (N : ℝ) * (ρ * dist o y * normWidth N (e α j₀) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i = j₀),
              dist (SquaredMidpointSpace.seg o y ρ) (x' i) * normWidth N (h i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i ≠ j₀),
              dist o (x' i) * normWidth N (h i)) := by
  intro B_max M_bound δ
  have hH_even : (∑ i : Fin k, h i) % 2 = 0 := even_sum_of_cauchyTensorObj_ne_zero hT_ne
  set H₀ : ℕ := ∑ i : Fin k, h i
  set M₀ : ℕ := H₀ / 2
  have hH₀_eq : 2 * M₀ = H₀ := by omega
  -- Extract cluster fusion data once for every direction `α ∈ allDirs S`
  obtain ⟨_, hfusion_all, _⟩ := cauchy_cluster_fusion
  have hdir_data : ∀ α : { α : Option K // α ∈ allDirs S },
      ∃ (ε_perm : ℤ)
        (I_fusion : ∀ (j : Fin (dirNumFibres pt α.1)) (ej : ℕ),
          ((i : { i : Fin k // dirBlk pt α.1 i = j }) → StrictPart (h i.1)) → StrictPart ej → K)
        (Q : Polynomial K)
        (P_I : (∀ i : Fin k, StrictPart (h i)) → Polynomial K),
        Q.eval 0 ≠ 0 ∧
        ∀ I : ∀ i : Fin k, StrictPart (h i),
          (algebraMap (Polynomial K) (RatFunc K) (P_I I) =
            algebraMap (Polynomial K) (RatFunc K) Q *
              (RatFunc.X : RatFunc K) ^ M₀ *
              pfaffianList
                (cauchyPairEntry (fun i : Fin k =>
                  RatFunc.C (dirP pt α.1 (dirBlk pt α.1 i)) + RatFunc.X * RatFunc.C (dirOff pt α.1 i)))
                (cauchyVerts I)) ∧
          ((P_I I : PowerSeries K) =
            (Q : PowerSeries K) *
              PowerSeries.mk (fun n : ℕ =>
                (ε_perm : K) *
                  ∑ e : Fin (dirNumFibres pt α.1) → Fin (2 * n + 1),
                    if ∑ j : Fin (dirNumFibres pt α.1), (e j).1 = 2 * n then
                      ∑ E : ∀ j : Fin (dirNumFibres pt α.1), StrictPart (e j).1,
                        pfaffianList (cauchyPairEntry (dirP pt α.1)) (cauchyVerts E) *
                          ∏ j : Fin (dirNumFibres pt α.1), I_fusion j (e j).1 (fun i => I i.1) (E j)
                    else 0)) := by
    intro α
    obtain ⟨ε_perm, I_fusion, _, _, _, _, hspec⟩ :=
      hfusion_all K (dirBlk pt α.1) (dirOff pt α.1) (dirOff_distinct hpt α.1) h
    obtain ⟨hQ0, _, P_I, hPI⟩ := hspec (dirP pt α.1) (dirP_injective pt α.1)
    refine ⟨ε_perm, I_fusion, _, P_I, hQ0, fun I => ⟨(hPI I).1, (hPI I).2.2⟩⟩
  choose ε_perm I_fusion Q_dir P_I_dir hQ0_dir hPI_dir using hdir_data
  -- Candidate index type for `(α, e)` with `∑ j, e j ≤ B_max`
  let Idx := Σ α : { α : Option K // α ∈ allDirs S },
    { e : Fin (dirNumFibres pt α.1) → Fin (B_max + 1) // ∑ j, (e j).1 ≤ B_max }
  have hIdx_card_le : Fintype.card Idx ≤ M_bound := by
    rw [Fintype.card_sigma]
    have hterm : ∀ α : { α : Option K // α ∈ allDirs S },
        Fintype.card { e : Fin (dirNumFibres pt α.1) → Fin (B_max + 1) // ∑ j, (e j).1 ≤ B_max } ≤
          (B_max + 1) ^ k := by
      intro α
      calc Fintype.card { e : Fin (dirNumFibres pt α.1) → Fin (B_max + 1) // ∑ j, (e j).1 ≤ B_max }
          ≤ Fintype.card (Fin (dirNumFibres pt α.1) → Fin (B_max + 1)) :=
            Fintype.card_subtype_le _
        _ = (B_max + 1) ^ dirNumFibres pt α.1 := by simp
        _ ≤ (B_max + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos _) (dirNumFibres_le pt α.1)
    calc ∑ α : { α : Option K // α ∈ allDirs S },
          Fintype.card { e : Fin (dirNumFibres pt α.1) → Fin (B_max + 1) // ∑ j, (e j).1 ≤ B_max }
        ≤ ∑ _α : { α : Option K // α ∈ allDirs S }, (B_max + 1) ^ k :=
          Finset.sum_le_sum fun α _ => hterm α
      _ = (allDirs S).card * (B_max + 1) ^ k := by
          simp [Finset.sum_const]
  let P_price := X.price hk x'
  let T_s0 := cauchyTensorObj K (fun i => (pt i).1 * s₀ + (pt i).2) h
  let H_T : ℝ := P_price.eval T_s0
  let thetaOf : Idx → PiTensorProduct K (fun i : Fin k => StrictPart (h i) → K) :=
    fun idx => thetaTensor (dirBlk pt idx.1.1) (dirP pt idx.1.1) h (I_fusion idx.1)
      (fun j => (idx.2.1 j).1)
  let Cheap : Set Idx :=
    { idx | thetaOf idx = 0 ∨
      P_price.eval (mkFintypeObj K (fun i => StrictPart (h i)) (thetaOf idx)) ≤ H_T - δ }
  let W : Submodule K (PiTensorProduct K (fun i : Fin k => StrictPart (h i) → K)) :=
    Submodule.span K (thetaOf '' Cheap)
  -- Show `T_s0.t ∉ W` by the sum bound
  have hT_notMem : T_s0.t ∉ W := by
    intro hmem
    obtain ⟨c, hc_supp, hsum_eq⟩ := mem_span_image_fintype thetaOf Cheap hmem
    let G : Finset Idx := Finset.univ.filter (fun idx => c idx • thetaOf idx ≠ 0)
    have hsum_G : T_s0.t = ∑ idx ∈ G, c idx • thetaOf idx := by
      rw [hsum_eq, ← Finset.sum_subset (Finset.filter_subset (fun idx : Idx => c idx • thetaOf idx ≠ 0) Finset.univ)]
      intro idx _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      exact hnot
    have hG_pos : 0 < G.card := by
      by_contra h0
      have hGe : G = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hGe, Finset.sum_empty] at hsum_G
      exact hT_ne hsum_G
    have hG_le : G.card ≤ M_bound :=
      le_trans (Finset.card_le_univ G) hIdx_card_le
    let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    have hsum_fin : T_s0.t = ∑ r : Fin G.card, c (eG r).1 • thetaOf (eG r).1 := by
      rw [hsum_G, ← Finset.sum_coe_sort]
      symm; exact Fintype.sum_equiv eG _ _ (fun _ => rfl)
    have hT_eval_eq : H_T =
        P_price.eval (mkFintypeObj K (fun i => StrictPart (h i))
          (∑ r : Fin G.card, c (eG r).1 • thetaOf (eG r).1)) := by
      show P_price.eval (mkFintypeObj K (fun i => StrictPart (h i)) T_s0.t) = _
      rw [hsum_fin]
    have hbound := price_sum_bound_fintype hk P_price (fun i => StrictPart (h i)) hG_pos
      (fun r => c (eG r).1 • thetaOf (eG r).1) (H_T - δ) (by rw [← hsum_fin]; exact hT_ne) (by
        intro r hr
        have hcr : c (eG r).1 ≠ 0 := fun h0 => hr (by rw [h0, zero_smul])
        have htr : thetaOf (eG r).1 ≠ 0 := fun h0 => hr (by rw [h0, smul_zero])
        have hcheap : (eG r).1 ∈ Cheap := hc_supp _ hcr
        rw [price_smul_eq_fintype hk P_price _ hcr htr]
        exact hcheap.resolve_left htr)
    rw [← hT_eval_eq] at hbound
    have hlog_le : Real.log (G.card : ℝ) ≤ Real.log (M_bound : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hG_pos) (Nat.cast_le.mpr hG_le)
    have hscale_nn : 0 ≤ P_price.scale := (price_basics.1 K hk P_price).1
    have hmul_le : P_price.scale * Real.log (G.card : ℝ) ≤ P_price.scale * Real.log (M_bound : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le hscale_nn
    linarith
  -- Pick a separating linear functional `Ξ` vanishing on `W` with `Ξ(T_s0.t) ≠ 0`
  obtain ⟨Ξ, hΞ_W, hΞ_T⟩ := exists_functional_vanishing_on_submodule W hT_notMem
  let ξ : (∀ i : Fin k, StrictPart (h i)) → K :=
    fun I => Ξ (tprod K (s := fun s => StrictPart (h s) → K) (fun s => Pi.single (I s) (1 : K)))
  have hΞ_eval : ∀ c : (∀ i : Fin k, StrictPart (h i)) → K,
      Ξ (∑ I, c I • tprod K (s := fun s => StrictPart (h s) → K) (fun s => Pi.single (I s) (1 : K))) =
        ∑ I, ξ I * c I := by
    intro c; rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => by rw [map_smul, smul_eq_mul, mul_comm]
  -- Define the rational function `f(s) = Ξ(C(h; z(s)))`
  let z_rat : Fin k → RatFunc K := fun i => RatFunc.C (pt i).1 * RatFunc.X + RatFunc.C (pt i).2
  let f : RatFunc K :=
    ∑ I : ∀ i : Fin k, StrictPart (h i),
      RatFunc.C (ξ I) * pfaffianList (cauchyPairEntry z_rat) (cauchyVerts I)
  have hz_inj_of_notMem : ∀ a : K, a ∉ finSlopes S →
      Function.Injective (fun i : Fin k => (pt i).1 * a + (pt i).2) := by
    intro a ha i₁ i₂ heq
    dsimp only at heq
    by_contra hne
    apply ha
    have h1_ne : (pt i₁).1 ≠ (pt i₂).1 := by
      intro h1
      have h2 : (pt i₁).2 = (pt i₂).2 := by rw [h1] at heq; exact add_left_cancel heq
      exact hne (hpt (Prod.ext h1 h2))
    refine Finset.mem_image.mpr ⟨(pt i₁, pt i₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hS_img ▸ Finset.mem_image_of_mem pt (Finset.mem_univ i₁),
         hS_img ▸ Finset.mem_image_of_mem pt (Finset.mem_univ i₂)⟩, h1_ne⟩, ?_⟩
    have hden : (pt i₂).1 - (pt i₁).1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1_ne)
    apply mul_right_cancel₀ hden
    rw [div_mul_cancel₀ _ hden]
    linear_combination heq
  have hf_reg : ∀ a : K, a ∉ finSlopes S →
      IsRegAt a f ∧
      evalRatAt a f = ∑ I, ξ I * pfaffianList (cauchyPairEntry (fun i => (pt i).1 * a + (pt i).2)) (cauchyVerts I) := by
    intro a ha
    have hinj := hz_inj_of_notMem a ha
    have hterm : ∀ I : ∀ i : Fin k, StrictPart (h i),
        IsRegAt a (RatFunc.C (ξ I) * pfaffianList (cauchyPairEntry z_rat) (cauchyVerts I)) ∧
        evalRatAt a (RatFunc.C (ξ I) * pfaffianList (cauchyPairEntry z_rat) (cauchyVerts I)) =
          ξ I * pfaffianList (cauchyPairEntry (fun i => (pt i).1 * a + (pt i).2)) (cauchyVerts I) := by
      intro I
      have hpf := pfaffianList_z_rat_reg_and_eval (fun i => (pt i).1) (fun i => (pt i).2) hinj
        (cauchyVerts I).length (cauchyVerts I) rfl
      refine ⟨isRegAt_mul (isRegAt_C a _) hpf.1, ?_⟩
      rw [evalRatAt_mul (isRegAt_C a _) hpf.1, evalRatAt_C, hpf.2]
    refine ⟨isRegAt_sum Finset.univ _ fun I _ => (hterm I).1, ?_⟩
    rw [evalRatAt_sum Finset.univ _ fun I _ => (hterm I).1]
    exact Finset.sum_congr rfl fun I _ => (hterm I).2
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hev := (hf_reg s₀ hs₀).2
    rw [hf0] at hev
    have h0 : evalRatAt s₀ (0 : RatFunc K) = 0 := by simp [evalRatAt]
    rw [h0] at hev
    apply hΞ_T
    change Ξ (∑ I, pfaffianList (cauchyPairEntry (fun i => (pt i).1 * s₀ + (pt i).2)) (cauchyVerts I) •
      tprod K (s := fun s => StrictPart (h s) → K) (fun s => Pi.single (I s) (1 : K))) = 0
    rw [hΞ_eval]
    exact hev.symm
  -- Power series expansion of `Ξ` applied to each direction `α`
  let P_dir : ∀ α : { α : Option K // α ∈ allDirs S }, Polynomial K :=
    fun α => ∑ I, Polynomial.C (ξ I) * P_I_dir α I
  let S_dir : ∀ α : { α : Option K // α ∈ allDirs S }, PowerSeries K :=
    fun α => PowerSeries.mk (fun n : ℕ =>
      (ε_perm α : K) *
        ∑ e : Fin (dirNumFibres pt α.1) → Fin (2 * n + 1),
          if ∑ j : Fin (dirNumFibres pt α.1), (e j).1 = 2 * n then
            Ξ (thetaTensor (dirBlk pt α.1) (dirP pt α.1) h (I_fusion α) (fun j => (e j).1))
          else 0)
  have hPS_dir : ∀ α : { α : Option K // α ∈ allDirs S },
      (P_dir α : PowerSeries K) = (Q_dir α : PowerSeries K) * S_dir α := by
    intro α
    have hsum_PS : (P_dir α : PowerSeries K) =
        (Q_dir α : PowerSeries K) *
          ∑ I : ∀ i : Fin k, StrictPart (h i),
            PowerSeries.C (ξ I) *
              PowerSeries.mk (fun n : ℕ =>
                (ε_perm α : K) *
                  ∑ e : Fin (dirNumFibres pt α.1) → Fin (2 * n + 1),
                    if ∑ j : Fin (dirNumFibres pt α.1), (e j).1 = 2 * n then
                      ∑ E : ∀ j : Fin (dirNumFibres pt α.1), StrictPart (e j).1,
                        pfaffianList (cauchyPairEntry (dirP pt α.1)) (cauchyVerts E) *
                          ∏ j : Fin (dirNumFibres pt α.1), I_fusion α j (e j).1 (fun i => I i.1) (E j)
                    else 0) := by
      have hcoe_sum : (P_dir α : PowerSeries K) =
          ∑ I : ∀ i : Fin k, StrictPart (h i),
            PowerSeries.C (ξ I) * (P_I_dir α I : PowerSeries K) := by
        show Polynomial.coeToPowerSeries.ringHom (∑ I, Polynomial.C (ξ I) * P_I_dir α I) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul]
        exact congrArg (· * (P_I_dir α I : PowerSeries K)) (Polynomial.coe_C (ξ I))
      rw [hcoe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [(hPI_dir α I).2]
      ring
    rw [hsum_PS]
    congr 1
    ext n
    rw [map_sum, PowerSeries.coeff_mk]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← mul_assoc, mul_comm (ξ _) (ε_perm α : K),
      mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · unfold thetaTensor; rw [hΞ_eval]
    · simp
  -- Extract order `n_α` and witness `e_α` at every `α ∈ allDirs S`
  have horder_fin : ∀ (a : K) (ha : a ∈ finSlopes S),
      let α : { α : Option K // α ∈ allDirs S } :=
        ⟨some a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some ha)⟩
      ∃ n : ℕ, PowerSeries.coeff n (S_dir α) ≠ 0 ∧
        n + f.denom.rootMultiplicity a = M₀ + f.num.rootMultiplicity a := by
    intro a ha α
    refine finite_slope_order_eq a M₀ hf_ne (P_dir α) (Q_dir α) (S_dir α) (hQ0_dir α) ?_ (hPS_dir α)
    simp only [P_dir, map_sum, map_mul, RatFunc.algebraMap_C]
    have hshift_eq : shiftRatFunc a f =
        ∑ I, RatFunc.C (ξ I) *
          pfaffianList
            (cauchyPairEntry (fun i : Fin k =>
              RatFunc.C (dirP pt (some a) (dirBlk pt (some a) i)) +
                RatFunc.X * RatFunc.C (dirOff pt (some a) i)))
            (cauchyVerts I) := by
      simp only [f, map_sum, map_mul, shiftRatFunc_C]
      refine Finset.sum_congr rfl fun I _ => ?_
      congr 1
      rw [pfaffianList_map_ringHom (shiftRatFunc a) z_rat (cauchyVerts I).length (cauchyVerts I) rfl]
      congr 1; funext u v; congr 1
      funext i
      simp only [z_rat, map_add, map_mul, shiftRatFunc_C, shiftRatFunc_X, dirP_dirBlk, projDir, dirOff]
      ring
    rw [hshift_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [(hPI_dir α I).1]
    ring
  have horder_inf :
      let α : { α : Option K // α ∈ allDirs S } := ⟨none, Finset.mem_insert_self _ _⟩
      ∃ n : ℕ, PowerSeries.coeff n (S_dir α) ≠ 0 ∧ n + f.num.natDegree = f.denom.natDegree := by
    intro α
    refine inf_slope_order_eq hf_ne (P_dir α) (Q_dir α) (S_dir α) (hQ0_dir α) ?_ (hPS_dir α)
    simp only [P_dir, map_sum, map_mul, RatFunc.algebraMap_C]
    have hinv_eq : invRatFunc f =
        (RatFunc.X : RatFunc K) ^ M₀ *
          ∑ I, RatFunc.C (ξ I) *
            pfaffianList
              (cauchyPairEntry (fun i : Fin k =>
                RatFunc.C (dirP pt none (dirBlk pt none i)) +
                  RatFunc.X * RatFunc.C (dirOff pt none i)))
              (cauchyVerts I) := by
      simp only [f, map_sum, map_mul, invRatFunc_C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [pfaffianList_map_ringHom invRatFunc z_rat (cauchyVerts I).length (cauchyVerts I) rfl]
      have hlen_even : (cauchyVerts I).length % 2 = 0 := by
        rw [← listWeight_mod_two, listWeight_cauchyVerts]; exact hH_even
      have hscale := pfaffianList_cauchyPairEntry_scale (c := (RatFunc.X : RatFunc K))
        RatFunc.X_ne_zero (fun i : Fin k => invRatFunc (z_rat i))
        (cauchyVerts I).length (cauchyVerts I) rfl hlen_even
      rw [listWeight_cauchyVerts] at hscale
      have hlin_eq : (fun i : Fin k => RatFunc.X * invRatFunc (z_rat i)) =
          (fun i : Fin k =>
            RatFunc.C (dirP pt none (dirBlk pt none i)) + RatFunc.X * RatFunc.C (dirOff pt none i)) := by
        funext i
        simp only [z_rat, map_add, map_mul, invRatFunc_C, invRatFunc_X, dirP_dirBlk, projDir, dirOff]
        have hcancel : (RatFunc.X : RatFunc K) * (RatFunc.C (pt i).1 * (RatFunc.X : RatFunc K)⁻¹) =
            RatFunc.C (pt i).1 := by
          rw [mul_left_comm, mul_inv_cancel₀ RatFunc.X_ne_zero, mul_one]
        rw [mul_add, hcancel]
      rw [hlin_eq] at hscale
      rw [← hscale]
      change RatFunc.C (ξ I) * ((RatFunc.X : RatFunc K) ^ M₀ * _) =
        (RatFunc.X : RatFunc K) ^ M₀ * (RatFunc.C (ξ I) * _)
      ring
    rw [hinv_eq, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [(hPI_dir α I).1]
    ring
  -- Package orders `n_dir α` for all `α ∈ allDirs S` and deduce `∑ α, n_dir α ≤ |finSlopes S| * M₀`
  choose n_fin hn_fin_ne hn_fin_eq using horder_fin
  obtain ⟨n_inf, hn_inf_ne, hn_inf_eq⟩ := horder_inf
  let n_dir : { α : Option K // α ∈ allDirs S } → ℕ := fun α =>
    match hα : α.1 with
    | none => n_inf
    | some a =>
      have ha : a ∈ finSlopes S := by
        have hm := α.2
        rw [hα] at hm
        unfold allDirs at hm
        rcases Finset.mem_insert.mp hm with h_abs | h_im
        · exact absurd h_abs (Option.some_ne_none a)
        · rcases Finset.mem_image.mp h_im with ⟨a', ha', heq⟩
          exact Option.some_injective K heq ▸ ha'
      n_fin a ha
  have hn_dir_ne : ∀ α : { α : Option K // α ∈ allDirs S },
      PowerSeries.coeff (n_dir α) (S_dir α) ≠ 0 := by
    intro ⟨α, hα⟩
    cases α with
    | none => exact hn_inf_ne
    | some a =>
      dsimp only [n_dir]
      exact hn_fin_ne a _
  have hn_sum_le : ∑ α : { α : Option K // α ∈ allDirs S }, n_dir α ≤ (finSlopes S).card * M₀ := by
    have hsum_split : ∑ α : { α : Option K // α ∈ allDirs S }, n_dir α =
        n_inf + ∑ a ∈ (finSlopes S).attach, n_fin a.1 a.2 := by
      let eDirs : Option (finSlopes S) ≃ { α : Option K // α ∈ allDirs S } :=
        { toFun := fun o => match o with
            | none => ⟨none, Finset.mem_insert_self _ _⟩
            | some a => ⟨some a.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some a.2)⟩
          invFun := fun α => match hα : α.1 with
            | none => none
            | some a =>
              some ⟨a, by
                have hm := α.2; rw [hα] at hm
                rcases Finset.mem_insert.mp hm with h0 | him
                · exact absurd h0 (Option.some_ne_none a)
                · rcases Finset.mem_image.mp him with ⟨a', ha', heq⟩
                  exact Option.some_injective K heq ▸ ha'⟩
          left_inv := fun o => by cases o <;> rfl
          right_inv := fun ⟨α, hα⟩ => by cases α <;> rfl }
      rw [← Fintype.sum_equiv eDirs _ _ (fun _ => rfl), Fintype.sum_option]
      rfl
    rw [hsum_split]
    have hden_roots : ∑ a ∈ finSlopes S, f.denom.rootMultiplicity a = f.denom.natDegree := by
      refine sum_rootMultiplicity_eq_natDegree_of_algClosed (RatFunc.denom_ne_zero f) (finSlopes S) ?_
      intro a ha0
      by_contra hnot
      exact (hf_reg a hnot).1 ha0
    have hnum_roots : ∑ a ∈ finSlopes S, f.num.rootMultiplicity a ≤ f.num.natDegree :=
      sum_rootMultiplicity_le_natDegree f.num (finSlopes S)
    have hsum_fin_eq : (∑ a ∈ (finSlopes S).attach, n_fin a.1 a.2) +
        (∑ a ∈ finSlopes S, f.denom.rootMultiplicity a) =
        (finSlopes S).card * M₀ + (∑ a ∈ finSlopes S, f.num.rootMultiplicity a) := by
      have h1 : ∑ a ∈ (finSlopes S).attach, (n_fin a.1 a.2 + f.denom.rootMultiplicity a.1) =
          ∑ a ∈ (finSlopes S).attach, (M₀ + f.num.rootMultiplicity a.1) :=
        Finset.sum_congr rfl fun a _ => hn_fin_eq a.1 a.2
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.card_attach, Finset.sum_attach (finSlopes S) (fun a => f.denom.rootMultiplicity a),
        Finset.sum_attach (finSlopes S) (fun a => f.num.rootMultiplicity a)] at h1
      exact h1
    omega
  -- Extract witness `e α` for each `α ∈ allDirs S` with `∑ j, e α j = 2 * n_dir α` and `Ξ(Θ) ≠ 0`
  have he_exists : ∀ α : { α : Option K // α ∈ allDirs S },
      ∃ e : Fin (dirNumFibres pt α.1) → ℕ,
        (∑ j : Fin (dirNumFibres pt α.1), e j = 2 * n_dir α) ∧
        Ξ (thetaTensor (dirBlk pt α.1) (dirP pt α.1) h (I_fusion α) e) ≠ 0 := by
    intro α
    have hne := hn_dir_ne α
    rw [PowerSeries.coeff_mk] at hne
    have hsum_ne : (∑ e : Fin (dirNumFibres pt α.1) → Fin (2 * n_dir α + 1),
        if ∑ j, (e j).1 = 2 * n_dir α then
          Ξ (thetaTensor (dirBlk pt α.1) (dirP pt α.1) h (I_fusion α) (fun j => (e j).1))
        else 0) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have hex : ∃ e : Fin (dirNumFibres pt α.1) → Fin (2 * n_dir α + 1),
        (if ∑ j, (e j).1 = 2 * n_dir α then
          Ξ (thetaTensor (dirBlk pt α.1) (dirP pt α.1) h (I_fusion α) (fun j => (e j).1))
        else 0) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hsum_ne (Finset.sum_eq_zero fun e _ => hall e)
    obtain ⟨ef, hef⟩ := hex
    split_ifs at hef with hsum_e
    · exact ⟨fun j => (ef j).1, hsum_e, hef⟩
    · exact absurd rfl hef
  choose e he_sum he_Ξ using he_exists
  -- Total doubled-energy bound
  have htotal_e : ∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1), e α j ≤ B_max := by
    calc ∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1), e α j
        = ∑ α : { α : Option K // α ∈ allDirs S }, 2 * n_dir α :=
          Finset.sum_congr rfl fun α _ => he_sum α
      _ = 2 * ∑ α : { α : Option K // α ∈ allDirs S }, n_dir α := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((finSlopes S).card * M₀) := Nat.mul_le_mul_left 2 hn_sum_le
      _ = (finSlopes S).card * (2 * M₀) := by ring
      _ = B_max := by rw [hH₀_eq]
  refine ⟨e, htotal_e, ?_⟩
  intro α j₀ y hy ρ hρ0 hρ1
  -- Show `(α, e α)` lies in `Idx`, hence is NOT in `Cheap`, so `H(Θ) ≥ H_T - δ`
  have he_le_B : ∑ j : Fin (dirNumFibres pt α.1), e α j ≤ B_max :=
    le_trans (Finset.single_le_sum (f := fun β : { α : Option K // α ∈ allDirs S } =>
      ∑ j : Fin (dirNumFibres pt β.1), e β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)) htotal_e
  let idx_α : Idx := ⟨α, ⟨fun j => ⟨e α j, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (f := e α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) he_le_B)⟩,
    he_le_B⟩⟩
  have htheta_eq : thetaOf idx_α = thetaTensor (dirBlk pt α.1) (dirP pt α.1) h (I_fusion α) (e α) := rfl
  have hnot_cheap : idx_α ∉ Cheap := by
    intro hch
    have hmemW : thetaOf idx_α ∈ W :=
      Submodule.subset_span ⟨idx_α, hch, rfl⟩
    exact he_Ξ α (htheta_eq ▸ hΞ_W _ hmemW)
  have htheta_ne : thetaTensor (dirBlk pt α.1) (dirP pt α.1) h (I_fusion α) (e α) ≠ 0 := by
    intro h0; exact hnot_cheap (Or.inl (htheta_eq.trans h0))
  have hprice_ge : H_T - δ ≤
      P_price.eval (mkFintypeObj K (fun i => StrictPart (h i))
        (thetaTensor (dirBlk pt α.1) (dirP pt α.1) h (I_fusion α) (e α))) := by
    by_contra hlt; push Not at hlt
    exact hnot_cheap (Or.inr (le_of_lt hlt))
  -- Combine with the two-node edge-tensor upper bound and `lambda_dim_growth`
  set z_ρ := SquaredMidpointSpace.seg o y ρ
  have hprice_le := price_thetaTensor_le X hk x' o z_ρ (dirBlk pt α.1) (dirP pt α.1) h
    (I_fusion α) (e α) j₀ htheta_ne
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le_w : ∀ m : ℕ, Real.log (strictPartDim m : ℝ) ≤ (N : ℝ) * normWidth N m := by
    intro m
    have h1 := lambda_dim_growth.1 m
    unfold normWidth
    rw [mul_div_cancel₀ _ (ne_of_gt hN_pos)]
    exact h1
  have hdist_oz : dist o z_ρ = ρ * dist o y :=
    SquaredMidpointSpace.seg_dist_left o y ρ (le_of_lt hρ0) hρ1
  have hstep1 : dist o z_ρ * Real.log (strictPartDim (e α j₀) : ℝ) ≤
      (N : ℝ) * (ρ * dist o y * normWidth N (e α j₀)) := by
    rw [hdist_oz]
    calc ρ * dist o y * Real.log (strictPartDim (e α j₀) : ℝ)
        ≤ ρ * dist o y * ((N : ℝ) * normWidth N (e α j₀)) :=
          mul_le_mul_of_nonneg_left (hlog_le_w _) (mul_nonneg (le_of_lt hρ0) dist_nonneg)
      _ = (N : ℝ) * (ρ * dist o y * normWidth N (e α j₀)) := by ring
  have hstep2 :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i = j₀),
        dist z_ρ (x' i) * Real.log (strictPartDim (h i) : ℝ)) ≤
      (N : ℝ) * (∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i = j₀),
        dist z_ρ (x' i) * normWidth N (h i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc dist z_ρ (x' i) * Real.log (strictPartDim (h i) : ℝ)
        ≤ dist z_ρ (x' i) * ((N : ℝ) * normWidth N (h i)) :=
          mul_le_mul_of_nonneg_left (hlog_le_w _) dist_nonneg
      _ = (N : ℝ) * (dist z_ρ (x' i) * normWidth N (h i)) := by ring
  have hstep3 :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i ≠ j₀),
        dist o (x' i) * Real.log (strictPartDim (h i) : ℝ)) ≤
      (N : ℝ) * (∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i ≠ j₀),
        dist o (x' i) * normWidth N (h i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc dist o (x' i) * Real.log (strictPartDim (h i) : ℝ)
        ≤ dist o (x' i) * ((N : ℝ) * normWidth N (h i)) :=
          mul_le_mul_of_nonneg_left (hlog_le_w _) dist_nonneg
      _ = (N : ℝ) * (dist o (x' i) * normWidth N (h i)) := by ring
  linarith

private lemma delta_div_N_tendsto_zero {k : ℕ} (D : ℝ) (hD_nn : 0 ≤ D)
    (d_fin : ℕ) (r : Fin k → ℝ)
    (N : ℕ → ℕ) (hN_ge : ∀ m : ℕ, m + 1 ≤ N m)
    (h_seq : ℕ → Fin k → ℕ)
    (hw_le_r1 : ∀ m i, normWidth (N m) (h_seq m i) ≤ r i + 1) :
    Tendsto (fun m : ℕ =>
      (D * Real.log (((d_fin + 1) * (d_fin * (∑ i : Fin k, h_seq m i) + 1) ^ k : ℕ) : ℝ) + 1) /
        (N m : ℝ)) atTop (𝓝 0) := by
  set C1 : ℝ := (2 / lambdaConst ^ 2) * ∑ i : Fin k, (r i + 1) ^ 2
  have hH_le : ∀ m : ℕ, (∑ i : Fin k, (h_seq m i : ℝ)) ≤ C1 * (N m : ℝ) ^ 2 := by
    intro m
    have hNm_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by have := hN_ge m; omega)
    have hsum_sq : ∑ i : Fin k, normWidth (N m) (h_seq m i) ^ 2 ≤ ∑ i : Fin k, (r i + 1) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (normWidth_nonneg _ _) (hw_le_r1 m i) 2
    simp_rw [normWidth_sq, ← Finset.mul_sum] at hsum_sq
    have hmul := mul_le_mul_of_nonneg_left hsum_sq
      (by positivity : (0 : ℝ) ≤ 2 * (N m : ℝ) ^ 2 / lambdaConst ^ 2)
    have hsimp : 2 * (N m : ℝ) ^ 2 / lambdaConst ^ 2 *
        (lambdaConst ^ 2 / (2 * (N m : ℝ) ^ 2) * ∑ i : Fin k, (h_seq m i : ℝ)) =
        ∑ i : Fin k, (h_seq m i : ℝ) := by
      field_simp [ne_of_gt lambdaConst_pos, ne_of_gt hNm_pos]
    rw [hsimp] at hmul
    calc ∑ i : Fin k, (h_seq m i : ℝ)
        ≤ 2 * (N m : ℝ) ^ 2 / lambdaConst ^ 2 * ∑ i : Fin k, (r i + 1) ^ 2 := hmul
      _ = C1 * (N m : ℝ) ^ 2 := by simp only [C1]; ring
  set C2 : ℝ := ((d_fin + 1 : ℕ) : ℝ) * ((d_fin : ℝ) * C1 + 1) ^ k
  have hC1_nn : 0 ≤ C1 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hC2_pos : 0 < C2 := by
    have h1 : (0 : ℝ) < ((d_fin + 1 : ℕ) : ℝ) := by positivity
    exact mul_pos h1 (pow_pos (by positivity) k)
  have hδ_bound : ∀ m : ℕ,
      let val := (D * Real.log (((d_fin + 1) * (d_fin * (∑ i : Fin k, h_seq m i) + 1) ^ k : ℕ) : ℝ) + 1) / (N m : ℝ)
      0 ≤ val ∧
      val ≤ (D * |Real.log C2| + 1) / ((m : ℝ) + 1) + (D * (4 * (k : ℝ))) / Real.sqrt ((m : ℝ) + 1) := by
    intro m val
    have hNm_ge : ((m : ℝ) + 1) ≤ (N m : ℝ) := by exact_mod_cast hN_ge m
    have hNm_pos : (0 : ℝ) < (N m : ℝ) := lt_of_lt_of_le (by positivity) hNm_ge
    have hNm_ge1 : (1 : ℝ) ≤ (N m : ℝ) := le_trans (by linarith) hNm_ge
    set M_m : ℕ := (d_fin + 1) * (d_fin * (∑ i : Fin k, h_seq m i) + 1) ^ k
    have hMm_ge1 : (1 : ℝ) ≤ (M_m : ℝ) := by
      have h1 : 1 ≤ d_fin + 1 := Nat.succ_pos _
      have h2 : 1 ≤ (d_fin * (∑ i : Fin k, h_seq m i) + 1) ^ k :=
        one_le_pow₀ (Nat.succ_le_succ (Nat.zero_le _))
      exact_mod_cast Nat.mul_le_mul h1 h2
    have hMm_le : (M_m : ℝ) ≤ C2 * (N m : ℝ) ^ (2 * k) := by
      have hinner : (d_fin : ℝ) * (∑ i : Fin k, (h_seq m i : ℝ)) + 1 ≤
          ((d_fin : ℝ) * C1 + 1) * (N m : ℝ) ^ 2 := by
        have h1 : (d_fin : ℝ) * (∑ i : Fin k, (h_seq m i : ℝ)) ≤
            (d_fin : ℝ) * (C1 * (N m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hH_le m) (Nat.cast_nonneg _)
        have hsq1 : (1 : ℝ) ≤ (N m : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hpow : ((d_fin : ℝ) * (∑ i : Fin k, (h_seq m i : ℝ)) + 1) ^ k ≤
          (((d_fin : ℝ) * C1 + 1) * (N m : ℝ) ^ 2) ^ k :=
        pow_le_pow_left₀ (by positivity) hinner k
      have hcast : (M_m : ℝ) = ((d_fin + 1 : ℕ) : ℝ) *
          ((d_fin : ℝ) * (∑ i : Fin k, (h_seq m i : ℝ)) + 1) ^ k := by
        simp only [M_m]; push_cast; rfl
      rw [hcast]
      calc ((d_fin + 1 : ℕ) : ℝ) * ((d_fin : ℝ) * (∑ i : Fin k, (h_seq m i : ℝ)) + 1) ^ k
          ≤ ((d_fin + 1 : ℕ) : ℝ) * (((d_fin : ℝ) * C1 + 1) * (N m : ℝ) ^ 2) ^ k :=
            mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = C2 * (N m : ℝ) ^ (2 * k) := by rw [mul_pow, ← pow_mul]; simp only [C2]; ring
    have hlog_nn : 0 ≤ Real.log (M_m : ℝ) := Real.log_nonneg hMm_ge1
    have hlog_le : Real.log (M_m : ℝ) ≤ |Real.log C2| + 4 * (k : ℝ) * Real.sqrt (N m : ℝ) := by
      have h1 : Real.log (M_m : ℝ) ≤ Real.log (C2 * (N m : ℝ) ^ (2 * k)) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one hMm_ge1) hMm_le
      rw [Real.log_mul (ne_of_gt hC2_pos) (ne_of_gt (pow_pos hNm_pos _)), Real.log_pow] at h1
      have h2 := real_log_le_two_sqrt hNm_pos
      have h3 : Real.log C2 ≤ |Real.log C2| := le_abs_self _
      have h4 : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [h4] at h1
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    constructor
    · exact div_nonneg (by nlinarith) (le_of_lt hNm_pos)
    · have hδ_le : D * Real.log (M_m : ℝ) + 1 ≤
          (D * |Real.log C2| + 1) + (D * (4 * (k : ℝ))) * Real.sqrt (N m : ℝ) := by nlinarith
      have hdiv1 : val ≤
          (D * |Real.log C2| + 1) / (N m : ℝ) +
          (D * (4 * (k : ℝ))) * Real.sqrt (N m : ℝ) / (N m : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hδ_le (le_of_lt hNm_pos)
      have hsqrt_div : Real.sqrt (N m : ℝ) / (N m : ℝ) = 1 / Real.sqrt (N m : ℝ) := by
        have hsq : Real.sqrt (N m : ℝ) * Real.sqrt (N m : ℝ) = (N m : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hNm_pos)
        have hne : Real.sqrt (N m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNm_pos)
        field_simp [hne]; linarith
      have hterm1 : (D * |Real.log C2| + 1) / (N m : ℝ) ≤ (D * |Real.log C2| + 1) / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hNm_ge
      have hterm2 : (D * (4 * (k : ℝ))) * Real.sqrt (N m : ℝ) / (N m : ℝ) ≤
          (D * (4 * (k : ℝ))) / Real.sqrt ((m : ℝ) + 1) := by
        rw [mul_div_assoc, hsqrt_div, mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt hNm_ge)
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set A1 : ℝ := D * |Real.log C2| + 1
  set A2 : ℝ := D * (4 * (k : ℝ))
  obtain ⟨M1, hM1⟩ := exists_nat_gt (2 * A1 / ε)
  obtain ⟨M2, hM2⟩ := exists_nat_gt ((2 * A2 / ε) ^ 2)
  refine ⟨max M1 M2, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_bound m).1]
  have hm1 : (M1 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hm)
  have hm2 : (M2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hm)
  have hlt1 : A1 / ((m : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp (by linarith : 2 * A1 / ε < (m : ℝ) + 1)
    linarith
  have hlt2 : A2 / Real.sqrt ((m : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hrt : 2 * A2 / ε < Real.sqrt ((m : ℝ) + 1) := by
      calc 2 * A2 / ε
          = Real.sqrt ((2 * A2 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have := (div_lt_iff₀ hε).mp hrt
    linarith
  linarith [(hδ_bound m).2]

private lemma tendsto_of_abs_le_inv_succ {f : ℕ → ℝ} {L : ℝ}
    (hf : ∀ m : ℕ, |f m - L| ≤ 1 / ((m : ℝ) + 1)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq]
  have hm' : 1 / ε < (m : ℝ) + 1 := lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hm)
  have hinv : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hm'
    linarith
  exact lt_of_le_of_lt (hf m) hinv

private lemma cluster_norm_le_of_limit {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {k : ℕ} (x' : Fin k → X) (o : X) (C : Finset (Fin k))
    (u : Ultrafilter ℕ) (E_seq δ_div w_e : ℕ → ℝ) (w_h : ℕ → Fin k → ℝ) (b : ℝ)
    (hb_nn : 0 ≤ b)
    (hE : Tendsto E_seq u (𝓝 (∑ i : Fin k, dist o (x' i) ^ 2)))
    (hδ : Tendsto δ_div u (𝓝 0))
    (hwe : Tendsto w_e u (𝓝 b))
    (hwh : ∀ i : Fin k, Tendsto (fun m => w_h m i) u (𝓝 (dist o (x' i))))
    (hineq : ∀ (m : ℕ) (y : X), y ≠ o → ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      E_seq m - δ_div m ≤
        ρ * dist o y * w_e m +
        ∑ i ∈ C, dist (SquaredMidpointSpace.seg o y ρ) (x' i) * w_h m i +
        ∑ i ∈ Finset.univ \ C, dist o (x' i) * w_h m i) :
    dirClusterNorm o x' C ≤ b := by
  refine dirClusterNorm_le_of_forall o x' C hb_nn fun y hy => ?_
  have hρ_ineq : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∑ i ∈ C, dist o (x' i) * (dist o (x' i) - dist (x' i) (SquaredMidpointSpace.seg o y ρ)) / ρ ≤
        b * dist o y := by
    intro ρ hρ0 hρ1
    set z_ρ := SquaredMidpointSpace.seg o y ρ
    have hL : Tendsto (fun m => E_seq m - δ_div m) u (𝓝 (∑ i : Fin k, dist o (x' i) ^ 2)) := by
      simpa using hE.sub hδ
    have hR : Tendsto (fun m =>
        ρ * dist o y * w_e m +
        ∑ i ∈ C, dist z_ρ (x' i) * w_h m i +
        ∑ i ∈ Finset.univ \ C, dist o (x' i) * w_h m i) u
        (𝓝 (ρ * dist o y * b +
          ∑ i ∈ C, dist z_ρ (x' i) * dist o (x' i) +
          ∑ i ∈ Finset.univ \ C, dist o (x' i) * dist o (x' i))) :=
      ((tendsto_const_nhds.mul hwe).add
        (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hwh i))).add
        (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hwh i))
    have hlim := le_of_tendsto_of_tendsto' hL hR (fun m => hineq m y hy ρ hρ0 hρ1)
    have hsplit : (∑ i : Fin k, dist o (x' i) ^ 2) =
        (∑ i ∈ C, dist o (x' i) ^ 2) + (∑ i ∈ Finset.univ \ C, dist o (x' i) ^ 2) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ C)]
    rw [hsplit] at hlim
    have hsq_id : ∀ i ∈ Finset.univ \ C, dist o (x' i) * dist o (x' i) = dist o (x' i) ^ 2 :=
      fun _ _ => (sq _).symm
    rw [Finset.sum_congr rfl hsq_id] at hlim
    have hsub_le : ∑ i ∈ C, dist o (x' i) * (dist o (x' i) - dist (x' i) z_ρ) ≤ ρ * (b * dist o y) := by
      have h1 : (∑ i ∈ C, dist o (x' i) * (dist o (x' i) - dist (x' i) z_ρ)) =
          (∑ i ∈ C, dist o (x' i) ^ 2) - (∑ i ∈ C, dist z_ρ (x' i) * dist o (x' i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dist_comm z_ρ (x' i)]; ring
      linarith
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ hρ0]
    linarith
  have htend : Tendsto (fun ρ : ℝ =>
      ∑ i ∈ C, dist o (x' i) * (dist o (x' i) - dist (x' i) (SquaredMidpointSpace.seg o y ρ)) / ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∑ i ∈ C, dirPairing o (x' i) y)) :=
    tendsto_finsetSum C fun i _ => tendsto_radial_diff_quot o (x' i) y
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
  exact hρ_ineq ρ hρ.1 (le_of_lt hρ.2)

private lemma euclidean_incidence_from_seqs {K : Type} [Field K]
    {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {k : ℕ} (S : Finset (K × K))
    (pt : Fin k → K × K) (hpt_inj : Function.Injective pt) (hS_img : S = Finset.univ.image pt)
    (x : K × K → X) (x' : Fin k → X) (hx' : x' = x ∘ pt) (o : X)
    (D : ℝ) (hD_nn : 0 ≤ D)
    (N : ℕ → ℕ) (hN_ge : ∀ m, m + 1 ≤ N m)
    (h_seq : ℕ → Fin k → ℕ) (E_val : ℕ → ℝ)
    (e_seq : ℕ → ∀ α : { α : Option K // α ∈ allDirs S }, Fin (dirNumFibres pt α.1) → ℕ)
    (hw_close : ∀ m i, |normWidth (N m) (h_seq m i) - dist o (x' i)| ≤ 1 / ((m : ℝ) + 1))
    (he_close : ∀ m, |E_val m / (N m : ℝ) - ∑ i : Fin k, dist o (x' i) ^ 2| ≤ 1 / ((m : ℝ) + 1))
    (he_tot : ∀ m, ∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1), e_seq m α j ≤
      (finSlopes S).card * (∑ i : Fin k, h_seq m i))
    (he_price : ∀ m (α : { α : Option K // α ∈ allDirs S }) (j₀ : Fin (dirNumFibres pt α.1))
      (y : X), y ≠ o → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      E_val m - (D * Real.log (((allDirs S).card *
        ((finSlopes S).card * (∑ i : Fin k, h_seq m i) + 1) ^ k : ℕ) : ℝ) + 1) ≤
      (N m : ℝ) * (ρ * dist o y * normWidth (N m) (e_seq m α j₀) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i = j₀),
          dist (SquaredMidpointSpace.seg o y ρ) (x' i) * normWidth (N m) (h_seq m i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i ≠ j₀),
          dist o (x' i) * normWidth (N m) (h_seq m i))) :
    ∑ α ∈ allDirs S, ∑ C ∈ fibres S α, dirClusterNorm o x C ^ 2 ≤
      (((allDirs S).card - 1 : ℕ) : ℝ) * ∑ p ∈ S, dist o (x p) ^ 2 := by
  have hsum_eq_S : ∑ i : Fin k, dist o (x' i) ^ 2 = ∑ p ∈ S, dist o (x p) ^ 2 := by
    rw [hS_img, Finset.sum_image (fun a _ b _ h => hpt_inj h), hx']; rfl
  have hsq_bound : ∀ m : ℕ,
      ∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1),
        normWidth (N m) (e_seq m α j) ^ 2 ≤
      ((finSlopes S).card : ℝ) * ∑ i : Fin k, normWidth (N m) (h_seq m i) ^ 2 := by
    intro m
    simp_rw [normWidth_sq, ← Finset.mul_sum]
    have hnat : (∑ α : { α : Option K // α ∈ allDirs S },
          ∑ j : Fin (dirNumFibres pt α.1), (e_seq m α j : ℝ)) ≤
        ((finSlopes S).card : ℝ) * ∑ i : Fin k, (h_seq m i : ℝ) := by
      exact_mod_cast he_tot m
    calc lambdaConst ^ 2 / (2 * (N m : ℝ) ^ 2) *
          (∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1), (e_seq m α j : ℝ))
        ≤ lambdaConst ^ 2 / (2 * (N m : ℝ) ^ 2) *
          (((finSlopes S).card : ℝ) * ∑ i : Fin k, (h_seq m i : ℝ)) :=
          mul_le_mul_of_nonneg_left hnat (by positivity)
      _ = ((finSlopes S).card : ℝ) *
          (lambdaConst ^ 2 / (2 * (N m : ℝ) ^ 2) * ∑ i : Fin k, (h_seq m i : ℝ)) := by ring
  have hw_le_r1 : ∀ m i, normWidth (N m) (h_seq m i) ≤ dist o (x' i) + 1 := by
    intro m i
    have h1 := (abs_sub_le_iff.mp (hw_close m i)).1
    have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  let R_sq : ℝ := ((finSlopes S).card : ℝ) * ∑ i : Fin k, (dist o (x' i) + 1) ^ 2
  let R_bd : ℝ := Real.sqrt R_sq
  have he_le_R : ∀ m α j, normWidth (N m) (e_seq m α j) ≤ R_bd := by
    intro m α j
    have hsq1 : normWidth (N m) (e_seq m α j) ^ 2 ≤ R_sq := by
      have h1 : normWidth (N m) (e_seq m α j) ^ 2 ≤
          ∑ j' : Fin (dirNumFibres pt α.1), normWidth (N m) (e_seq m α j') ^ 2 :=
        Finset.single_le_sum (f := fun j' => normWidth (N m) (e_seq m α j') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ j' : Fin (dirNumFibres pt α.1), normWidth (N m) (e_seq m α j') ^ 2) ≤
          ∑ β : { α : Option K // α ∈ allDirs S }, ∑ j' : Fin (dirNumFibres pt β.1),
            normWidth (N m) (e_seq m β j') ^ 2 :=
        Finset.single_le_sum
          (f := fun β : { α : Option K // α ∈ allDirs S } =>
            ∑ j' : Fin (dirNumFibres pt β.1), normWidth (N m) (e_seq m β j') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ α)
      have h3 : (∑ i : Fin k, normWidth (N m) (h_seq m i) ^ 2) ≤
          ∑ i : Fin k, (dist o (x' i) + 1) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (normWidth_nonneg _ _) (hw_le_r1 m i) 2
      exact le_trans (le_trans h1 h2)
        (le_trans (hsq_bound m) (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
    calc normWidth (N m) (e_seq m α j)
        = Real.sqrt (normWidth (N m) (e_seq m α j) ^ 2) := (Real.sqrt_sq (normWidth_nonneg _ _)).symm
      _ ≤ Real.sqrt R_sq := Real.sqrt_le_sqrt hsq1
  let δ_seq : ℕ → ℝ := fun m =>
    D * Real.log (((allDirs S).card * ((finSlopes S).card * (∑ i : Fin k, h_seq m i) + 1) ^ k : ℕ) : ℝ) + 1
  have hδ_tendsto : Tendsto (fun m : ℕ => δ_seq m / (N m : ℝ)) atTop (𝓝 0) := by
    have hraw := delta_div_N_tendsto_zero D hD_nn
      (finSlopes S).card (fun i => dist o (x' i)) N hN_ge h_seq hw_le_r1
    simpa [δ_seq, allDirs_card S] using hraw
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu_le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hb_ex : ∀ p : (Σ α : { α : Option K // α ∈ allDirs S }, Fin (dirNumFibres pt α.1)),
      ∃ b : ℝ, b ∈ Set.Icc 0 R_bd ∧
        Tendsto (fun m : ℕ => normWidth (N m) (e_seq m p.1 p.2)) u (𝓝 b) := fun p =>
    isCompact_Icc.ultrafilter_le_nhds (u.map fun m => normWidth (N m) (e_seq m p.1 p.2))
      (le_principal_iff.mpr (Filter.eventually_map.mpr
        (Filter.Eventually.of_forall fun m => ⟨normWidth_nonneg _ _, he_le_R m p.1 p.2⟩)))
  obtain ⟨b_sig, hb_all⟩ := Classical.skolem.mp hb_ex
  have hb_mem := fun α j => (hb_all ⟨α, j⟩).1
  have hb_tend := fun α j => (hb_all ⟨α, j⟩).2
  have hw_tend : ∀ i : Fin k, Tendsto (fun m : ℕ => normWidth (N m) (h_seq m i)) u (𝓝 (dist o (x' i))) :=
    fun i => (tendsto_of_abs_le_inv_succ fun m => hw_close m i).mono_left hu_le
  have hE_tend : Tendsto (fun m : ℕ => E_val m / (N m : ℝ)) u (𝓝 (∑ i : Fin k, dist o (x' i) ^ 2)) :=
    (tendsto_of_abs_le_inv_succ he_close).mono_left hu_le
  have hδ_u : Tendsto (fun m : ℕ => δ_seq m / (N m : ℝ)) u (𝓝 0) := hδ_tendsto.mono_left hu_le
  have hb_sq_sum :
      ∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1), b_sig ⟨α, j⟩ ^ 2 ≤
        ((finSlopes S).card : ℝ) * ∑ i : Fin k, dist o (x' i) ^ 2 :=
    le_of_tendsto_of_tendsto'
      (tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun j _ => (hb_tend α j).pow 2)
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (hw_tend i).pow 2)) hsq_bound
  have hK_le_b : ∀ (α : { α : Option K // α ∈ allDirs S }) (j₀ : Fin (dirNumFibres pt α.1)),
      dirClusterNorm o x' (Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i = j₀)) ≤ b_sig ⟨α, j₀⟩ := by
    intro α j₀
    refine cluster_norm_le_of_limit x' o _ u
      (fun m => E_val m / (N m : ℝ))
      (fun m => δ_seq m / (N m : ℝ)) (fun m => normWidth (N m) (e_seq m α j₀))
      (fun m i => normWidth (N m) (h_seq m i)) (b_sig ⟨α, j₀⟩) (hb_mem α j₀).1 hE_tend hδ_u (hb_tend α j₀) hw_tend ?_
    intro m y hy ρ hρ0 hρ1
    have hNm_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by have := hN_ge m; omega)
    have hsum_comp :
        (∑ i ∈ Finset.univ \ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i = j₀),
          dist o (x' i) * normWidth (N m) (h_seq m i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i ≠ j₀),
          dist o (x' i) * normWidth (N m) (h_seq m i) :=
      Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    rw [hsum_comp, ← sub_div, div_le_iff₀ hNm_pos, mul_comm _ (N m : ℝ)]
    have hraw := he_price m α j₀ y hy ρ hρ0 hρ1
    dsimp only [δ_seq]
    exact hraw
  have hD_sub : (allDirs S).card - 1 = (finSlopes S).card := by rw [allDirs_card]; omega
  rw [hD_sub, ← hsum_eq_S]
  calc ∑ α ∈ allDirs S, ∑ C ∈ fibres S α, dirClusterNorm o x C ^ 2
      = ∑ α : { α : Option K // α ∈ allDirs S }, ∑ C ∈ fibres S α.1, dirClusterNorm o x C ^ 2 :=
        (Finset.sum_coe_sort (allDirs S) _).symm
    _ = ∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1),
          dirClusterNorm o x ((Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i = j)).image pt) ^ 2 :=
        Finset.sum_congr rfl fun α _ => sum_fibres_eq_sum_dirNumFibres hS_img α.1 _
    _ = ∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1),
          dirClusterNorm o x' (Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i = j)) ^ 2 := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1; rw [hx']; exact dirClusterNorm_image_injective o x hpt_inj _
    _ ≤ ∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1), b_sig ⟨α, j⟩ ^ 2 :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (dirClusterNorm_nonneg _ _ _) (hK_le_b α j) 2
    _ ≤ ((finSlopes S).card : ℝ) * ∑ i : Fin k, dist o (x' i) ^ 2 := hb_sq_sum

private lemma euclidean_incidence_indexed (K : Type) [Field K] [IsAlgClosed K]
    (X : SpectralSpace K) [SquaredMidpointSpace X.carrier]
    (hEnergy : ∀ {k : ℕ} (hk : 1 < k) (x : Fin k → X.carrier) (o : X.carrier),
      (∀ z : X.carrier, ∑ i : Fin k, dist o (x i) ^ 2 ≤ ∑ i : Fin k, dist z (x i) ^ 2) →
      ∀ (z : Fin k → K), Function.Injective z →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∃ e : Fin k → ℕ, (cauchyTensorObj K z e).t ≠ 0 ∧
          (∀ i : Fin k, |normWidth N (e i) - dist o (x i)| ≤ ε) ∧
          |(X.price hk x).eval (cauchyTensorObj K z e) / (N : ℝ) -
            ∑ i : Fin k, dist o (x i) ^ 2| ≤ ε)
    {k : ℕ} (hk : 1 < k) (S : Finset (K × K))
    (pt : Fin k → K × K) (hpt_inj : Function.Injective pt) (hS_img : S = Finset.univ.image pt)
    (x : K × K → X.carrier) (x' : Fin k → X.carrier) (hx' : x' = x ∘ pt)
    (o : X.carrier)
    (ho' : ∀ z : X.carrier, ∑ i : Fin k, dist o (x' i) ^ 2 ≤ ∑ i : Fin k, dist z (x' i) ^ 2) :
    ∑ α ∈ allDirs S, ∑ C ∈ fibres S α, dirClusterNorm o x C ^ 2 ≤
      (((allDirs S).card - 1 : ℕ) : ℝ) * ∑ p ∈ S, dist o (x p) ^ 2 := by
  obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset (finSlopes S)
  have hz0_inj : Function.Injective (fun i : Fin k => (pt i).1 * s₀ + (pt i).2) := by
    intro i₁ i₂ heq; dsimp only at heq; by_contra hne; apply hs₀
    have h1_ne : (pt i₁).1 ≠ (pt i₂).1 := by
      intro h1
      have h2 : (pt i₁).2 = (pt i₂).2 := by rw [h1] at heq; exact add_left_cancel heq
      exact hne (hpt_inj (Prod.ext h1 h2))
    refine Finset.mem_image.mpr ⟨(pt i₁, pt i₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hS_img ▸ Finset.mem_image_of_mem pt (Finset.mem_univ i₁),
         hS_img ▸ Finset.mem_image_of_mem pt (Finset.mem_univ i₂)⟩, h1_ne⟩, ?_⟩
    have hden : (pt i₂).1 - (pt i₁).1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1_ne)
    apply mul_right_cancel₀ hden; rw [div_mul_cancel₀ _ hden]; linear_combination heq
  have hseq : ∀ m : ℕ, ∃ (N : ℕ) (h : Fin k → ℕ),
      m + 1 ≤ N ∧
      (cauchyTensorObj K (fun i => (pt i).1 * s₀ + (pt i).2) h).t ≠ 0 ∧
      (∀ i : Fin k, |normWidth N (h i) - dist o (x' i)| ≤ 1 / ((m : ℝ) + 1)) ∧
      |(X.price hk x').eval (cauchyTensorObj K (fun i => (pt i).1 * s₀ + (pt i).2) h) / (N : ℝ) -
        ∑ i : Fin k, dist o (x' i) ^ 2| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨N₀, _, hN₀⟩ := hEnergy hk x' o ho' _ hz0_inj _ (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
    obtain ⟨h, hne, hw, he⟩ := hN₀ (max N₀ (m + 1)) (le_max_left _ _)
    exact ⟨max N₀ (m + 1), h, le_max_right _ _, hne, hw, he⟩
  obtain ⟨N, hseq1⟩ := Classical.skolem.mp hseq
  obtain ⟨h_seq, hseq2⟩ := Classical.skolem.mp hseq1
  have hcl : ∀ m : ℕ,
      ∃ e : ∀ α : { α : Option K // α ∈ allDirs S }, Fin (dirNumFibres pt α.1) → ℕ,
        (∑ α : { α : Option K // α ∈ allDirs S }, ∑ j : Fin (dirNumFibres pt α.1), e α j ≤
          (finSlopes S).card * (∑ i : Fin k, h_seq m i)) ∧
        ∀ (α : { α : Option K // α ∈ allDirs S }) (j₀ : Fin (dirNumFibres pt α.1))
          (y : X.carrier) (_hy : y ≠ o) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
          (X.price hk x').eval (cauchyTensorObj K (fun i => (pt i).1 * s₀ + (pt i).2) (h_seq m)) -
            ((X.price hk x').scale *
              Real.log (((allDirs S).card * ((finSlopes S).card * (∑ i : Fin k, h_seq m i) + 1) ^ k : ℕ) : ℝ) + 1) ≤
            (N m : ℝ) * (ρ * dist o y * normWidth (N m) (e α j₀) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i = j₀),
                dist (SquaredMidpointSpace.seg o y ρ) (x' i) * normWidth (N m) (h_seq m i) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => dirBlk pt α.1 i ≠ j₀),
                dist o (x' i) * normWidth (N m) (h_seq m i)) :=
    fun m => single_N_cluster_bounds X hk S pt hpt_inj hS_img x' o s₀ hs₀
      (N m) (le_trans (Nat.succ_pos m) (hseq2 m).1) (h_seq m) (hseq2 m).2.1
  obtain ⟨e_seq, he_all⟩ := Classical.skolem.mp hcl
  exact euclidean_incidence_from_seqs S pt hpt_inj hS_img x x' hx' o
    (X.price hk x').scale (price_basics.1 K hk (X.price hk x')).1
    N (fun m => (hseq2 m).1) h_seq
    (fun m => (X.price hk x').eval (cauchyTensorObj K (fun i => (pt i).1 * s₀ + (pt i).2) (h_seq m)))
    e_seq (fun m => (hseq2 m).2.2.1) (fun m => (hseq2 m).2.2.2)
    (fun m => (he_all m).1) (fun m => (he_all m).2)

private lemma euclidean_incidence_main (K : Type) [Field K] [IsAlgClosed K]
    (X : SpectralSpace K) [SquaredMidpointSpace X.carrier]
    (_hseg : SquaredMidpointSpace.seg = X.seg)
    (hEnergy : ∀ {k : ℕ} (hk : 1 < k) (x : Fin k → X.carrier) (o : X.carrier),
      (∀ z : X.carrier, ∑ i : Fin k, dist o (x i) ^ 2 ≤ ∑ i : Fin k, dist z (x i) ^ 2) →
      ∀ (z : Fin k → K), Function.Injective z →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∃ e : Fin k → ℕ, (cauchyTensorObj K z e).t ≠ 0 ∧
          (∀ i : Fin k, |normWidth N (e i) - dist o (x i)| ≤ ε) ∧
          |(X.price hk x).eval (cauchyTensorObj K z e) / (N : ℝ) -
            ∑ i : Fin k, dist o (x i) ^ 2| ≤ ε)
    (S : Finset (K × K)) (hS : 2 ≤ S.card)
    (x : K × K → X.carrier) (o : X.carrier)
    (ho : ∀ z : X.carrier, ∑ i ∈ S, dist o (x i) ^ 2 ≤ ∑ i ∈ S, dist z (x i) ^ 2) :
    ∑ L ∈ secants S, dirClusterNorm o x L ^ 2 ≤
      ∑ i ∈ S, ((((secants S).filter (fun L => i ∈ L)).card - 1 : ℕ) : ℝ) *
        dist o (x i) ^ 2 := by
  refine reduction_to_fibre_sum hS x o ?_
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let pt : Fin S.card → K × K := fun i => (eS i).1
  have hpt_inj : Function.Injective pt := fun i₁ i₂ h => eS.injective (Subtype.ext h)
  have hS_img : S = Finset.univ.image pt := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, pt]
    constructor
    · intro hp; exact ⟨eS.symm ⟨p, hp⟩, congrArg Subtype.val (eS.apply_symm_apply ⟨p, hp⟩)⟩
    · rintro ⟨i, rfl⟩; exact (eS i).2
  have ho' : ∀ z : X.carrier, ∑ i : Fin S.card, dist o ((x ∘ pt) i) ^ 2 ≤
      ∑ i : Fin S.card, dist z ((x ∘ pt) i) ^ 2 := by
    intro z
    have h1 : ∀ w : X.carrier, ∑ i : Fin S.card, dist w ((x ∘ pt) i) ^ 2 = ∑ p ∈ S, dist w (x p) ^ 2 := by
      intro w
      conv_rhs => rw [hS_img]
      rw [Finset.sum_image (fun a _ b _ h => hpt_inj h)]
      rfl
    rw [h1 o, h1 z]; exact ho z
  exact euclidean_incidence_indexed K X hEnergy (by omega : 1 < S.card) S pt hpt_inj hS_img
    x (x ∘ pt) rfl o ho'

end SimpleOmega94.EuclideanIncidence

open SimpleOmega94.EuclideanIncidence in
theorem solution :
    ∀ (K : Type) [Field K] [IsAlgClosed K]
      (X : SimpleOmega94.SpectralSpace K) [SimpleOmega94.SquaredMidpointSpace X.carrier],
      SimpleOmega94.SquaredMidpointSpace.seg = X.seg →
      (∀ {k : ℕ} (hk : 1 < k) (x : Fin k → X.carrier) (o : X.carrier),
        (∀ z : X.carrier, ∑ i : Fin k, dist o (x i) ^ 2 ≤ ∑ i : Fin k, dist z (x i) ^ 2) →
        ∀ (z : Fin k → K), Function.Injective z →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          ∃ e : Fin k → ℕ, (SimpleOmega94.cauchyTensorObj K z e).t ≠ 0 ∧
            (∀ i : Fin k, |SimpleOmega94.normWidth N (e i) - dist o (x i)| ≤ ε) ∧
            |(X.price hk x).eval (SimpleOmega94.cauchyTensorObj K z e) / (N : ℝ) -
              ∑ i : Fin k, dist o (x i) ^ 2| ≤ ε) →
      let collinear : K × K → K × K → K × K → Prop :=
        fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
      let secants : Finset (K × K) → Finset (Finset (K × K)) :=
        fun S => ((S.product S).filter (fun p => p.1 ≠ p.2)).image
          (fun p => S.filter (fun c => collinear p.1 p.2 c))
      ∀ (S : Finset (K × K)), 2 ≤ S.card →
        ∀ (x : K × K → X.carrier) (o : X.carrier),
          (∀ z : X.carrier, ∑ i ∈ S, dist o (x i) ^ 2 ≤ ∑ i ∈ S, dist z (x i) ^ 2) →
          ∑ L ∈ secants S, SimpleOmega94.dirClusterNorm o x L ^ 2 ≤
            ∑ i ∈ S, ((((secants S).filter (fun L => i ∈ L)).card - 1 : ℕ) : ℝ) *
              dist o (x i) ^ 2 :=
  fun K _ _ X _ hseg hEnergy S hS x o ho =>
    euclidean_incidence_main K X hseg hEnergy S hS x o ho
