-- Prove2me | solution 1 for PottsCIZeroFree.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:06:11.220747+00:00
-- url     : https://prove2.me/submissions/af81c51f-bf75-42e0-bf72-1095de2e2387

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

open MarkovMixing

/-- The total variation distance is nonnegative and bounded by the `ℓ¹` distance. -/
theorem l43_tv_bounds {V : Type*} [Fintype V] [DecidableEq V] (μ ν : V → ℝ) :
    0 ≤ tvDist μ ν ∧ tvDist μ ν ≤ ∑ x, |μ x - ν x| := by
  unfold tvDist
  have hb : ∀ A : Finset V, |∑ x ∈ A, μ x - ∑ x ∈ A, ν x| ≤ ∑ x, |μ x - ν x| := by
    intro A
    rw [← Finset.sum_sub_distrib]
    calc |∑ x ∈ A, (μ x - ν x)| ≤ ∑ x ∈ A, |μ x - ν x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, |μ x - ν x| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => abs_nonneg _)
  have hbdd : BddAbove (Set.range fun A : Finset V => |∑ x ∈ A, μ x - ∑ x ∈ A, ν x|) :=
    ⟨_, by rintro _ ⟨A, rfl⟩; exact hb A⟩
  exact ⟨le_trans (abs_nonneg _) (le_ciSup hbdd ∅), ciSup_le hb⟩

/-- The product coupling. -/
theorem l43_prod_coupling {V : Type*} [Fintype V] [DecidableEq V] {μ ν : V → ℝ}
    (hμ : IsDist μ) (hν : IsDist ν) : IsCoupling μ ν (fun p => μ p.1 * ν p.2) := by
  refine ⟨⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only
    simp_rw [← Finset.mul_sum, hν.2, mul_one, hμ.2]
  · intro x
    simp only
    rw [← Finset.mul_sum, hν.2, mul_one]
  · intro y
    simp only
    rw [← Finset.sum_mul, hμ.2, one_mul]

/-- Costs of couplings are nonnegative for a nonnegative cost function. -/
theorem l43_cost_nonneg {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ)
    (hd0 : ∀ a b, 0 ≤ d a b) {μ ν : V → ℝ} {q : V × V → ℝ} (hq : IsCoupling μ ν q) :
    0 ≤ ∑ p : V × V, d p.1 p.2 * q p :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hd0 _ _) (hq.1.1 p)

/-- The truncation factor `r` with `r μ' ≤ μ` and `μ' (1 - r) ≤ |μ - μ'|`. -/
theorem l43_factor (m m' : ℝ) (hm : 0 ≤ m) :
    let r := if m' ≤ m then (1 : ℝ) else m / m'
    0 ≤ r ∧ r ≤ 1 ∧ r * m' ≤ m ∧ m' * (1 - r) ≤ |m - m'| := by
  intro r
  by_cases h : m' ≤ m
  · have hr : r = 1 := if_pos h
    rw [hr]
    refine ⟨zero_le_one, le_rfl, by linarith, by simp⟩
  · have hr : r = m / m' := if_neg h
    push Not at h
    have hm' : 0 < m' := lt_of_le_of_lt hm h
    rw [hr]
    refine ⟨div_nonneg hm hm'.le, (div_le_one hm').mpr h.le, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hm'.ne']
    · rw [mul_sub, mul_one, mul_div_cancel₀ _ hm'.ne', abs_sub_comm,
        abs_of_pos (by linarith)]

/-- Perturbation of a coupling: a coupling of `μ', ν'` can be turned into a coupling of `μ, ν`
whose cost exceeds the original by at most `M` times the `ℓ¹` displacement of the marginals. -/
theorem l43_perturb {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) (M : ℝ)
    (hd0 : ∀ a b, 0 ≤ d a b) (hdM : ∀ a b, d a b ≤ M) (hM : 0 ≤ M)
    {μ ν μ' ν' : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν)
    {q : V × V → ℝ} (hq : IsCoupling μ' ν' q) :
    ∃ q', IsCoupling μ ν q' ∧ ∑ p : V × V, d p.1 p.2 * q' p ≤
      ∑ p : V × V, d p.1 p.2 * q p + M * (∑ a, |μ a - μ' a| + ∑ b, |ν b - ν' b|) := by
  obtain ⟨⟨hq0, hq1⟩, hrow, hcol⟩ := hq
  set r : V → ℝ := fun a => if μ' a ≤ μ a then (1 : ℝ) else μ a / μ' a with hr_def
  set s : V → ℝ := fun b => if ν' b ≤ ν b then (1 : ℝ) else ν b / ν' b with hs_def
  have hr : ∀ a, 0 ≤ r a ∧ r a ≤ 1 ∧ r a * μ' a ≤ μ a ∧ μ' a * (1 - r a) ≤ |μ a - μ' a| :=
    fun a => l43_factor (μ a) (μ' a) (hμ.1 a)
  have hs : ∀ b, 0 ≤ s b ∧ s b ≤ 1 ∧ s b * ν' b ≤ ν b ∧ ν' b * (1 - s b) ≤ |ν b - ν' b| :=
    fun b => l43_factor (ν b) (ν' b) (hν.1 b)
  set q₁ : V × V → ℝ := fun p => r p.1 * s p.2 * q p with hq₁_def
  have hq₁0 : ∀ p, 0 ≤ q₁ p := fun p =>
    mul_nonneg (mul_nonneg (hr p.1).1 (hs p.2).1) (hq0 p)
  have hq₁le : ∀ p, q₁ p ≤ q p := by
    intro p
    have h1 : r p.1 * s p.2 ≤ 1 := by
      calc r p.1 * s p.2 ≤ 1 * 1 :=
            mul_le_mul (hr p.1).2.1 (hs p.2).2.1 (hs p.2).1 zero_le_one
        _ = 1 := one_mul 1
    calc q₁ p = (r p.1 * s p.2) * q p := rfl
      _ ≤ 1 * q p := mul_le_mul_of_nonneg_right h1 (hq0 p)
      _ = q p := one_mul _
  set α : V → ℝ := fun a => μ a - ∑ b, q₁ (a, b) with hα_def
  set β : V → ℝ := fun b => ν b - ∑ a, q₁ (a, b) with hβ_def
  have hα0 : ∀ a, 0 ≤ α a := by
    intro a
    have : ∑ b, q₁ (a, b) ≤ r a * μ' a := by
      rw [← hrow a, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      calc q₁ (a, b) = r a * (s b * q (a, b)) := by simp only [hq₁_def]; ring
        _ ≤ r a * q (a, b) := by
          refine mul_le_mul_of_nonneg_left ?_ (hr a).1
          calc s b * q (a, b) ≤ 1 * q (a, b) :=
                mul_le_mul_of_nonneg_right (hs b).2.1 (hq0 _)
            _ = q (a, b) := one_mul _
    have := (hr a).2.2.1
    simp only [hα_def]
    linarith
  have hβ0 : ∀ b, 0 ≤ β b := by
    intro b
    have : ∑ a, q₁ (a, b) ≤ s b * ν' b := by
      rw [← hcol b, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      calc q₁ (a, b) = s b * (r a * q (a, b)) := by simp only [hq₁_def]; ring
        _ ≤ s b * q (a, b) := by
          refine mul_le_mul_of_nonneg_left ?_ (hs b).1
          calc r a * q (a, b) ≤ 1 * q (a, b) :=
                mul_le_mul_of_nonneg_right (hr a).2.1 (hq0 _)
            _ = q (a, b) := one_mul _
    have := (hs b).2.2.1
    simp only [hβ_def]
    linarith
  set D : ℝ := ∑ a, α a with hD_def
  have hD_eq : D = 1 - ∑ p, q₁ p := by
    simp only [hD_def, hα_def, Finset.sum_sub_distrib, hμ.2, Fintype.sum_prod_type]
  have hDβ : ∑ b, β b = D := by
    rw [hD_eq]
    simp only [hβ_def, Finset.sum_sub_distrib, hν.2, Fintype.sum_prod_type_right]
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun a _ => hα0 a
  -- the corrected coupling
  set q' : V × V → ℝ := fun p => q₁ p + α p.1 * β p.2 / D with hq'_def
  have hαD : ∀ a, α a * D / D = α a := by
    intro a
    by_cases hD : D = 0
    · have : α a ≤ D := Finset.single_le_sum (fun i _ => hα0 i) (Finset.mem_univ a)
      have : α a = 0 := le_antisymm (by linarith) (hα0 a)
      rw [this]; simp
    · field_simp
  have hβD : ∀ b, D * β b / D = β b := by
    intro b
    by_cases hD : D = 0
    · have : β b ≤ D := hDβ ▸ Finset.single_le_sum (fun i _ => hβ0 i) (Finset.mem_univ b)
      have : β b = 0 := le_antisymm (by linarith) (hβ0 b)
      rw [this]; simp
    · field_simp
  have hrow' : ∀ a, ∑ b, q' (a, b) = μ a := by
    intro a
    simp only [hq'_def, Finset.sum_add_distrib]
    rw [← Finset.sum_div, ← Finset.mul_sum, hDβ, hαD a]
    simp only [hα_def]; ring
  have hcol' : ∀ b, ∑ a, q' (a, b) = ν b := by
    intro b
    simp only [hq'_def, Finset.sum_add_distrib]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    change ∑ a, q₁ (a, b) + D * β b / D = ν b
    rw [hβD b]
    simp only [hβ_def]; ring
  refine ⟨q', ⟨⟨fun p => ?_, ?_⟩, hrow', hcol'⟩, ?_⟩
  · exact add_nonneg (hq₁0 p) (div_nonneg (mul_nonneg (hα0 _) (hβ0 _)) hD0)
  · rw [Fintype.sum_prod_type]
    simp_rw [hrow']
    exact hμ.2
  · -- cost estimate
    have hsplit : ∑ p : V × V, d p.1 p.2 * q' p =
        ∑ p : V × V, d p.1 p.2 * q₁ p + ∑ p : V × V, d p.1 p.2 * (α p.1 * β p.2 / D) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hq'_def]; ring
    have h1 : ∑ p : V × V, d p.1 p.2 * q₁ p ≤ ∑ p : V × V, d p.1 p.2 * q p :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hq₁le p) (hd0 _ _)
    have h2 : ∑ p : V × V, d p.1 p.2 * (α p.1 * β p.2 / D) ≤ M * D := by
      calc ∑ p : V × V, d p.1 p.2 * (α p.1 * β p.2 / D)
          ≤ ∑ p : V × V, M * (α p.1 * β p.2 / D) :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hdM _ _)
              (div_nonneg (mul_nonneg (hα0 _) (hβ0 _)) hD0)
        _ = M * (D * D / D) := by
            rw [← Finset.mul_sum, ← Finset.sum_div, Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, hDβ]
            rw [← Finset.sum_mul]
        _ ≤ M * D := by
            refine mul_le_mul_of_nonneg_left ?_ hM
            by_cases hD : D = 0
            · rw [hD]; simp
            · rw [mul_div_assoc, div_self hD, mul_one]
    have h3 : D ≤ ∑ a, |μ a - μ' a| + ∑ b, |ν b - ν' b| := by
      have hq1' : ∑ p, q p = 1 := hq1
      have hD' : D = ∑ p : V × V, q p * (1 - r p.1 * s p.2) := by
        have : ∑ p : V × V, q p * (1 - r p.1 * s p.2) = ∑ p, q p - ∑ p, q₁ p := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hq₁_def]; ring
        rw [this, hq1', hD_eq]
      have hA : ∑ p : V × V, q p * (1 - r p.1) = ∑ a, μ' a * (1 - r a) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        rw [← Finset.sum_mul, hrow a]
      have hB : ∑ p : V × V, q p * (1 - s p.2) = ∑ b, ν' b * (1 - s b) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only
        rw [← Finset.sum_mul, hcol b]
      calc D = ∑ p : V × V, q p * (1 - r p.1 * s p.2) := hD'
        _ ≤ ∑ p : V × V, (q p * (1 - r p.1) + q p * (1 - s p.2)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have := mul_nonneg (mul_nonneg (hq0 p) (sub_nonneg.mpr (hr p.1).2.1))
              (sub_nonneg.mpr (hs p.2).2.1)
            nlinarith
        _ = ∑ a, μ' a * (1 - r a) + ∑ b, ν' b * (1 - s b) := by
            rw [Finset.sum_add_distrib, hA, hB]
        _ ≤ ∑ a, |μ a - μ' a| + ∑ b, |ν b - ν' b| :=
            add_le_add (Finset.sum_le_sum fun a _ => (hr a).2.2.2)
              (Finset.sum_le_sum fun b _ => (hs b).2.2.2)
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left h3 hM]

/-- One-sided Lipschitz bound for the transportation distance. -/
theorem l43_transport_le {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) (M : ℝ)
    (hd0 : ∀ a b, 0 ≤ d a b) (hdM : ∀ a b, d a b ≤ M) (hM : 0 ≤ M)
    {μ ν μ' ν' : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν) (hμ' : IsDist μ') (hν' : IsDist ν') :
    transportDist d μ ν ≤
      transportDist d μ' ν' + M * (∑ a, |μ a - μ' a| + ∑ b, |ν b - ν' b|) := by
  set K := M * (∑ a, |μ a - μ' a| + ∑ b, |ν b - ν' b|)
  have hne : ({e : ℝ | ∃ q : V × V → ℝ, IsCoupling μ' ν' q ∧
      e = ∑ p : V × V, d p.1 p.2 * q p}).Nonempty :=
    ⟨_, _, l43_prod_coupling hμ' hν', rfl⟩
  have hbdd : BddBelow {e : ℝ | ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
      e = ∑ p : V × V, d p.1 p.2 * q p} := by
    refine ⟨0, ?_⟩
    rintro e ⟨q, hq, rfl⟩
    exact l43_cost_nonneg d hd0 hq
  have : transportDist d μ ν - K ≤ transportDist d μ' ν' := by
    unfold transportDist
    refine le_csInf hne ?_
    rintro e ⟨q, hq, rfl⟩
    obtain ⟨q', hq', hcost⟩ := l43_perturb d M hd0 hdM hM hμ hν hq
    have : sInf {e : ℝ | ∃ q : V × V → ℝ, IsCoupling μ ν q ∧
        e = ∑ p : V × V, d p.1 p.2 * q p} ≤ ∑ p : V × V, d p.1 p.2 * q' p :=
      csInf_le hbdd ⟨q', hq', rfl⟩
    linarith
  linarith

/-- Two-sided Lipschitz bound for the transportation distance. -/
theorem l43_transport_abs {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) (M : ℝ)
    (hd0 : ∀ a b, 0 ≤ d a b) (hdM : ∀ a b, d a b ≤ M) (hM : 0 ≤ M)
    {μ ν μ' ν' : V → ℝ} (hμ : IsDist μ) (hν : IsDist ν) (hμ' : IsDist μ') (hν' : IsDist ν') :
    |transportDist d μ' ν' - transportDist d μ ν| ≤
      M * (∑ a, |μ' a - μ a| + ∑ b, |ν' b - ν b|) := by
  have h1 := l43_transport_le d M hd0 hdM hM hμ hν hμ' hν'
  have h2 := l43_transport_le d M hd0 hdM hM hμ' hν' hμ hν
  have e1 : ∑ a, |μ a - μ' a| = ∑ a, |μ' a - μ a| :=
    Finset.sum_congr rfl fun a _ => abs_sub_comm _ _
  have e2 : ∑ b, |ν b - ν' b| = ∑ b, |ν' b - ν b| :=
    Finset.sum_congr rfl fun b _ => abs_sub_comm _ _
  rw [e1, e2] at h1
  rw [abs_le]
  constructor <;> linarith

/-- Facts about one normalized family of weights near `0`. -/
theorem l43_family {Ω : Type*} [Fintype Ω] (w : ℝ → Ω → ℝ)
    (hnn : ∀ x, 0 ≤ x → ∀ ω, 0 ≤ w x ω)
    (hc : ∀ ω, ContinuousWithinAt (fun x => w x ω) (Set.Ici 0) 0)
    (hpos : 0 < ∑ ω, w 0 ω) :
    (∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IsDist (fun ω => w x ω / ∑ ω', w x ω')) ∧
      IsDist (fun ω => w 0 ω / ∑ ω', w 0 ω') ∧
      Filter.Tendsto (fun x => ∑ ω, |w x ω / ∑ ω', w x ω' - w 0 ω / ∑ ω', w 0 ω'|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdist : ∀ x, 0 ≤ x → 0 < ∑ ω, w x ω → IsDist (fun ω => w x ω / ∑ ω', w x ω') := by
    intro x hx hS
    refine ⟨fun ω => div_nonneg (hnn x hx ω) hS.le, ?_⟩
    rw [← Finset.sum_div, div_self hS.ne']
  have hsum : Filter.Tendsto (fun x => ∑ ω, w x ω) (nhdsWithin 0 (Set.Ici 0))
      (nhds (∑ ω, w 0 ω)) :=
    tendsto_finsetSum _ fun ω _ => hc ω
  have hmono : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 (Set.Ici 0) :=
    nhdsWithin_mono _ Set.Ioi_subset_Ici_self
  refine ⟨?_, hdist 0 le_rfl hpos, ?_⟩
  · have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ∑ ω, w x ω :=
      (hsum.mono_left hmono).eventually (lt_mem_nhds hpos)
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hx0
    exact hdist x (le_of_lt hx0) hx
  · have hω : ∀ ω, Filter.Tendsto (fun x => w x ω / ∑ ω', w x ω') (nhdsWithin 0 (Set.Ioi 0))
        (nhds (w 0 ω / ∑ ω', w 0 ω')) := fun ω =>
      (((hc ω).tendsto).div hsum hpos.ne').mono_left hmono
    have : Filter.Tendsto (fun x => ∑ ω, |w x ω / ∑ ω', w x ω' - w 0 ω / ∑ ω', w 0 ω'|)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ ω, |w 0 ω / ∑ ω', w 0 ω' - w 0 ω / ∑ ω', w 0 ω'|)) :=
      tendsto_finsetSum _ fun ω _ => ((hω ω).sub tendsto_const_nhds).abs
    simpa using this

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (w₀ w₁ : ℝ → Ω → ℝ)
    (hnn₀ : ∀ x, 0 ≤ x → ∀ ω, 0 ≤ w₀ x ω) (hnn₁ : ∀ x, 0 ≤ x → ∀ ω, 0 ≤ w₁ x ω)
    (hc₀ : ∀ ω, ContinuousWithinAt (fun x => w₀ x ω) (Set.Ici 0) 0)
    (hc₁ : ∀ ω, ContinuousWithinAt (fun x => w₁ x ω) (Set.Ici 0) 0)
    (hpos₀ : 0 < ∑ ω, w₀ 0 ω) (hpos₁ : 0 < ∑ ω, w₁ 0 ω) :
    let μ₀ : ℝ → Ω → ℝ := fun x ω => w₀ x ω / ∑ ω', w₀ x ω'
    let μ₁ : ℝ → Ω → ℝ := fun x ω => w₁ x ω / ∑ ω', w₁ x ω'
    Filter.Tendsto (fun x => MarkovMixing.tvDist (μ₀ x) (μ₀ 0)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) ∧
      Filter.Tendsto (fun x => MarkovMixing.tvDist (μ₁ x) (μ₁ 0)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) ∧
      ∀ d : Ω → Ω → ℝ, (∀ a, d a a = 0) → (∀ a b, d a b = 0 → a = b) →
        (∀ a b, d a b = d b a) → (∀ a b c, d a c ≤ d a b + d b c) →
        Filter.Tendsto (fun x => MarkovMixing.transportDist d (μ₀ x) (μ₁ x))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (MarkovMixing.transportDist d (μ₀ 0) (μ₁ 0))) ∧
          ∀ B : ℝ → ℝ,
            (∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), MarkovMixing.transportDist d (μ₀ x) (μ₁ x) ≤ B x) →
            ((MarkovMixing.transportDist d (μ₀ 0) (μ₁ 0) : ℝ) : EReal) ≤
              Filter.liminf (fun x => ((B x : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
  intro μ₀ μ₁
  obtain ⟨hev₀, hd₀, hL₀⟩ := l43_family w₀ hnn₀ hc₀ hpos₀
  obtain ⟨hev₁, hd₁, hL₁⟩ := l43_family w₁ hnn₁ hc₁ hpos₁
  have htv : ∀ (μ : ℝ → Ω → ℝ),
      Filter.Tendsto (fun x => ∑ ω, |μ x ω - μ 0 ω|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      Filter.Tendsto (fun x => MarkovMixing.tvDist (μ x) (μ 0)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
    intro μ hμ
    exact squeeze_zero (fun x => (l43_tv_bounds (μ x) (μ 0)).1)
      (fun x => (l43_tv_bounds (μ x) (μ 0)).2) hμ
  refine ⟨htv μ₀ hL₀, htv μ₁ hL₁, ?_⟩
  intro d hdd _ hsymm htri
  have hd0 : ∀ a b, 0 ≤ d a b := by
    intro a b
    have h := htri a b a
    rw [hdd a, hsymm b a] at h
    linarith
  set M : ℝ := ∑ p : Ω × Ω, d p.1 p.2 with hM_def
  have hM : 0 ≤ M := Finset.sum_nonneg fun p _ => hd0 _ _
  have hdM : ∀ a b, d a b ≤ M := fun a b =>
    Finset.single_le_sum (f := fun p : Ω × Ω => d p.1 p.2) (fun p _ => hd0 _ _)
      (Finset.mem_univ (a, b))
  have hT : Filter.Tendsto (fun x => MarkovMixing.transportDist d (μ₀ x) (μ₁ x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (MarkovMixing.transportDist d (μ₀ 0) (μ₁ 0))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto
        (fun x => M * (∑ a, |μ₀ x a - μ₀ 0 a| + ∑ b, |μ₁ x b - μ₁ 0 b|))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have := (hL₀.add hL₁).const_mul M
      simpa using this
    refine squeeze_zero' (Filter.Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
    filter_upwards [hev₀, hev₁] with x hx₀ hx₁
    rw [Real.norm_eq_abs]
    exact l43_transport_abs d M hd0 hdM hM hd₀ hd₁ hx₀ hx₁
  refine ⟨hT, ?_⟩
  intro B hB
  have hT' : Filter.Tendsto (fun x => ((MarkovMixing.transportDist d (μ₀ x) (μ₁ x) : ℝ) : EReal))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((MarkovMixing.transportDist d (μ₀ 0) (μ₁ 0) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hT
  rw [← hT'.liminf_eq]
  exact Filter.liminf_le_liminf (hB.mono fun x hx => EReal.coe_le_coe_iff.mpr hx)
