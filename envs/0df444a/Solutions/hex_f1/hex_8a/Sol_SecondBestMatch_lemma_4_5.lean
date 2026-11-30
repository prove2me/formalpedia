-- Prove2me | solution 1 for SecondBestMatch.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:43:07.558037+00:00
-- url     : https://prove2.me/submissions/34d69c70-358b-4ce9-813c-06e8d4c30aa3

import Mathlib
import Definitions.hex_c3.hex_7b.Def_MatchingGFT_TightE_Quantile
import Definitions.hex_69.hex_54.Def_MatchingGFT_TightE_Regions
import Definitions.hex_37.hex_2d.Def_MatchingGFT_TightE_Regularity
import Definitions.hex_7c.hex_af.Def_SecondBestMatch_IsFiniteSupportLaw
import Definitions.hex_63.hex_f4.Def_SecondBestMatch_LibQ
import Definitions.hex_ef.hex_b5.Def_SecondBestMatch_betaExpect
import Definitions.hex_01.hex_5d.Def_SecondBestMatch_contractRegion
import Definitions.hex_2f.hex_b7.Def_SecondBestMatch_discVirtualCost
import Definitions.hex_e7.hex_9c.Def_SecondBestMatch_gCoeff

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.L45Aux

set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem atoms_sub (hfin : IsFiniteSupportLaw ν) :
    ∃ s : Finset ℝ, atoms ν ⊆ ↑s ∧ ν (↑s)ᶜ = 0 := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨s, fun x hx => ?_, hs⟩
  by_contra h
  have h1 : ν {x} ≤ ν (↑s)ᶜ := measure_mono (by simpa using h)
  rw [hs] at h1
  simp only [atoms, mem_setOf_eq] at hx
  exact absurd (lt_of_lt_of_le hx h1) (lt_irrefl 0)

theorem atoms_finite (hfin : IsFiniteSupportLaw ν) : (atoms ν).Finite := by
  obtain ⟨s, hs, -⟩ := atoms_sub ν hfin
  exact s.finite_toSet.subset hs

theorem atoms_unit (hν : IsSupportedOnUnit ν) : atoms ν ⊆ Icc 0 1 := by
  intro x hx
  by_contra h
  have h0 : ν (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff measurableSet_Icc]; exact hν
  have h1 : ν {x} ≤ ν (Icc (0 : ℝ) 1)ᶜ := measure_mono (by simpa using h)
  rw [h0] at h1
  simp only [atoms, mem_setOf_eq] at hx
  exact absurd (lt_of_lt_of_le hx h1) (lt_irrefl 0)

theorem null_of_noAtoms (hfin : IsFiniteSupportLaw ν) (U : Set ℝ)
    (hU : ∀ x ∈ U, x ∉ atoms ν) : ν U = 0 := by
  classical
  obtain ⟨s, -, hs⟩ := atoms_sub ν hfin
  have h1 : U ⊆ (⋃ x ∈ s.filter (· ∈ U), ({x} : Set ℝ)) ∪ (↑s)ᶜ := by
    intro x hx
    by_cases hxs : x ∈ s
    · left; simp [hxs, hx]
    · right; simpa using hxs
  refine nonpos_iff_eq_zero.1 ?_
  calc ν U ≤ ν ((⋃ x ∈ s.filter (· ∈ U), ({x} : Set ℝ)) ∪ (↑s)ᶜ) := measure_mono h1
    _ ≤ ν (⋃ x ∈ s.filter (· ∈ U), ({x} : Set ℝ)) + ν (↑s)ᶜ := measure_union_le _ _
    _ ≤ (∑ x ∈ s.filter (· ∈ U), ν {x}) + 0 := by
        gcongr
        · exact measure_biUnion_finset_le _ _
        · rw [hs]
    _ = 0 := by
        simp only [add_zero]
        apply Finset.sum_eq_zero
        intro x hx
        have := hU x (Finset.mem_filter.1 hx).2
        simp only [atoms, mem_setOf_eq, not_lt] at this
        exact nonpos_iff_eq_zero.1 this

theorem real_Iic_eq (c : ℝ) : ν.real (Iic c) = ν.real (Iio c) + ν.real {c} := by
  rw [← Iio_insert, insert_eq, union_comm]
  exact measureReal_union (by simp) (measurableSet_singleton c)

/-- Structure below a point: either no atom below `c` (and no mass), or the previous atom. -/
theorem below (hfin : IsFiniteSupportLaw ν) (c : ℝ) :
    (atoms ν ∩ Iio c = ∅ ∧ ν.real (Iio c) = 0) ∨
    (sSup (atoms ν ∩ Iio c) ∈ atoms ν ∧ sSup (atoms ν ∩ Iio c) < c ∧
      ν.real (Iio c) = ν.real (Iic (sSup (atoms ν ∩ Iio c)))) := by
  have hfinA : (atoms ν ∩ Iio c).Finite := (atoms_finite ν hfin).subset inter_subset_left
  rcases (atoms ν ∩ Iio c).eq_empty_or_nonempty with h | h
  · left
    refine ⟨h, ?_⟩
    have : ν (Iio c) = 0 := null_of_noAtoms ν hfin _ (fun x hx hxa => by
      have : x ∈ atoms ν ∩ Iio c := ⟨hxa, hx⟩
      rw [h] at this; exact this)
    simp [Measure.real, this]
  · right
    have hm := h.csSup_mem hfinA
    set m := sSup (atoms ν ∩ Iio c)
    refine ⟨hm.1, hm.2, ?_⟩
    have hnull : ν (Ioo m c) = 0 := null_of_noAtoms ν hfin _ (fun x hx hxa => by
      have : x ≤ m := le_csSup hfinA.bddAbove ⟨hxa, hx.2⟩
      linarith [hx.1])
    rw [← Iic_union_Ioo_eq_Iio hm.2, measureReal_union (Set.disjoint_left.2 (fun x hx1 hx2 => by
      simp only [mem_Iic, mem_Ioo] at hx1 hx2; linarith [hx2.1])) measurableSet_Ioo]
    simp [Measure.real, hnull]

variable {ν}

/-- Quantile facts at `σ ∈ (0,1)`. -/
theorem sq_atom (hfin : IsFiniteSupportLaw ν) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    sellerQuantile ν σ ∈ atoms ν ∧ ν.real (Iio (sellerQuantile ν σ)) < σ ∧
      σ ≤ ν.real (Iic (sellerQuantile ν σ)) := by
  set c := sellerQuantile ν σ
  have h1 : σ ≤ ν.real (Iic c) := (Bridge.AuxB.sq_le_iff ν hσ c).1 le_rfl
  have h2 : ν.real (Iio c) < σ := by
    rcases below ν hfin c with ⟨-, h0⟩ | ⟨-, hlt, heq⟩
    · rw [h0]; exact hσ.1
    · rw [heq]
      by_contra hc; push Not at hc
      have := (Bridge.AuxB.sq_le_iff ν hσ _).2 hc
      linarith
  refine ⟨?_, h2, h1⟩
  show 0 < ν {c}
  have := real_Iic_eq ν c
  have hpos : 0 < ν.real {c} := by linarith
  rw [measureReal_def] at hpos
  exact (ENNReal.toReal_pos_iff.1 hpos).1

theorem sq_eq {c σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (h1 : ν.real (Iio c) < σ) (h2 : σ ≤ ν.real (Iic c)) : sellerQuantile ν σ = c := by
  apply le_antisymm ((Bridge.AuxB.sq_le_iff ν hσ c).2 h2)
  by_contra hlt; push Not at hlt
  have h3 := (Bridge.AuxB.sq_le_iff ν hσ _).1 le_rfl
  have h4 : ν.real (Iic (sellerQuantile ν σ)) ≤ ν.real (Iio c) :=
    measureReal_mono (Iic_subset_Iio.2 hlt)
  linarith

variable (ν) in
theorem S_nonneg (hν : IsSupportedOnUnit ν) (hfin : IsFiniteSupportLaw ν) (c : ℝ) :
    0 ≤ sSup (atoms ν ∩ Iio c) := by
  rcases (atoms ν ∩ Iio c).eq_empty_or_nonempty with h | h
  · rw [h, Real.sSup_empty]
  · have hm := h.csSup_mem ((atoms_finite ν hfin).subset inter_subset_left)
    exact (atoms_unit ν hν hm.1).1

variable (ν) in
theorem S_mono (hν : IsSupportedOnUnit ν) (hfin : IsFiniteSupportLaw ν) :
    Monotone (fun c => sSup (atoms ν ∩ Iio c)) := by
  intro c c' hcc'
  rcases (atoms ν ∩ Iio c).eq_empty_or_nonempty with h | h
  · simp only [h, Real.sSup_empty]; exact S_nonneg ν hν hfin c'
  · exact csSup_le_csSup ((atoms_finite ν hfin).subset inter_subset_left).bddAbove h
      (inter_subset_inter_right _ (Iio_subset_Iio hcc'))

variable (ν) in
theorem psi_meas (hν : IsSupportedOnUnit ν) (hfin : IsFiniteSupportLaw ν) :
    Measurable (discVirtualCost ν) := by
  have h1 : Measurable (fun c => ν.real (Iio c)) :=
    Monotone.measurable (fun a b h => measureReal_mono (Iio_subset_Iio h))
  have h2 : Measurable (fun c => ν.real (Iic c)) :=
    Monotone.measurable (fun a b h => measureReal_mono (Iic_subset_Iic.2 h))
  have h3 : Measurable (fun c => ν.real {c}) := by
    have : (fun c => ν.real {c}) = fun c => ν.real (Iic c) - ν.real (Iio c) :=
      funext fun c => by rw [real_Iic_eq]; ring
    rw [this]; exact h2.sub h1
  have h4 := (S_mono ν hν hfin).measurable
  exact measurable_id.add (((measurable_id.sub h4).mul h1).div h3)

theorem psiQ_bound (hfin : IsFiniteSupportLaw ν) :
    ∃ K, ∀ r ∈ Ioo (0:ℝ) 1, |discVirtualCost ν (sellerQuantile ν r)| ≤ K := by
  obtain ⟨K, hK⟩ := ((atoms_finite ν hfin).image (fun c => |discVirtualCost ν c|)).bddAbove
  exact ⟨K, fun r hr => hK ⟨_, (sq_atom hfin hr).1, rfl⟩⟩

theorem psiQ_intOn (hν : IsSupportedOnUnit ν) (hfin : IsFiniteSupportLaw ν) :
    IntegrableOn (fun r => discVirtualCost ν (sellerQuantile ν r)) (Icc 0 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  obtain ⟨K, hK⟩ := psiQ_bound hfin
  refine Measure.integrableOn_of_bounded (M := K) (by simp [Real.volume_Ioo])
    ((psi_meas ν hν hfin).comp (Bridge.measurable_sellerQuantile ν)).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun r hr => by simpa [Real.norm_eq_abs] using hK r hr)

theorem psiQ_ii (hν : IsSupportedOnUnit ν) (hfin : IsFiniteSupportLaw ν) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (fun r => discVirtualCost ν (sellerQuantile ν r)) volume a b :=
  ((psiQ_intOn hν hfin).mono_set (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

theorem const_piece {c : ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hA : ν.real (Iio c) ≤ a) (hB : b ≤ ν.real (Iic c)) :
    ∫ r in a..b, discVirtualCost ν (sellerQuantile ν r) = (b - a) * discVirtualCost ν c := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => discVirtualCost ν c)
    (fun r hr => by
      simp only
      rw [sq_eq (c := c) ⟨by linarith [hr.1], by linarith [hr.2]⟩ (by linarith [hr.1])
        (by linarith [hr.2])])]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul]

theorem tele (hν : IsSupportedOnUnit ν) (hfin : IsFiniteSupportLaw ν) :
    ∀ n : ℕ, ∀ c ∈ atoms ν, (atoms ν ∩ Iio c).ncard = n →
    ∫ r in (0:ℝ)..ν.real (Iic c), discVirtualCost ν (sellerQuantile ν r) = ν.real (Iic c) * c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc hn
  have hm : 0 < ν.real {c} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (ne_of_gt hc) (measure_ne_top _ _)
  have hA0 : 0 ≤ ν.real (Iio c) := measureReal_nonneg
  have hI1 : ν.real (Iic c) ≤ 1 := measureReal_le_one
  have hsplit := real_Iic_eq ν c
  rcases below ν hfin c with ⟨-, h0⟩ | ⟨hmem, hlt, heq⟩
  · have hψ : discVirtualCost ν c = c := by simp [discVirtualCost, h0]
    rw [const_piece le_rfl hI1 measureReal_nonneg (by rw [h0]) le_rfl, hψ]; ring
  · set m' := sSup (atoms ν ∩ Iio c) with hm'
    have hlt' : (atoms ν ∩ Iio m').ncard < n := by
      rw [← hn]
      apply Set.ncard_lt_ncard _ ((atoms_finite ν hfin).subset inter_subset_left)
      rw [Set.ssubset_iff_of_subset (inter_subset_inter_right _ (Iio_subset_Iio hlt.le))]
      exact ⟨m', ⟨hmem, hlt⟩, fun h => lt_irrefl m' (h.2 : m' < m')⟩
    have hih := ih _ hlt' m' hmem rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := ν.real (Iio c))
      (psiQ_ii hν hfin le_rfl (by linarith) hA0) (psiQ_ii hν hfin hA0 hI1 (by linarith)),
      const_piece hA0 hI1 (by linarith) le_rfl le_rfl, heq, hih]
    rw [heq] at hsplit
    have hmne : ν.real {c} ≠ 0 := hm.ne'
    simp only [discVirtualCost, ← hm', heq]
    rw [hsplit]
    field_simp
    ring

theorem prefix_le (hν : IsSupportedOnUnit ν) (hfin : IsFiniteSupportLaw ν) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) :
    ∫ r in (0:ℝ)..x, discVirtualCost ν (sellerQuantile ν r) ≤ x * sellerQuantile ν x := by
  rcases hx.1.eq_or_lt with h0 | hpos
  · subst h0; simp
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hpos, hx.2⟩
  obtain ⟨hc, hA, hx2⟩ := sq_atom hfin hx'
  set c := sellerQuantile ν x with hcdef
  have hm : 0 < ν.real {c} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (ne_of_gt hc) (measure_ne_top _ _)
  have hA0 : 0 ≤ ν.real (Iio c) := measureReal_nonneg
  have hsplit := real_Iic_eq ν c
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ν.real (Iio c))
      (psiQ_ii hν hfin le_rfl (by linarith [hx.2]) hA0) (psiQ_ii hν hfin hA0 hx.2.le hA.le),
      const_piece hA0 hx.2.le hA.le le_rfl hx2]
  rcases below ν hfin c with ⟨-, h0⟩ | ⟨hmem, hlt, heq⟩
  · have hψ : discVirtualCost ν c = c := by simp [discVirtualCost, h0]
    rw [hψ, h0]; simp
  · set m' := sSup (atoms ν ∩ Iio c) with hm'
    have hih := tele hν hfin _ m' hmem rfl
    rw [heq, hih]
    rw [heq] at hsplit hA hA0
    have hcm : 0 ≤ c - m' := by linarith
    have key : (x - ν.real (Iic m')) * ((c - m') * ν.real (Iic m') / ν.real {c}) ≤
        (c - m') * ν.real (Iic m') := by
      rw [show (x - ν.real (Iic m')) * ((c - m') * ν.real (Iic m') / ν.real {c}) =
        ((x - ν.real (Iic m')) / ν.real {c}) * ((c - m') * ν.real (Iic m')) by ring]
      exact mul_le_of_le_one_left (mul_nonneg hcm hA0) (div_le_one_of_le₀ (by linarith) hm.le)
    simp only [discVirtualCost, ← hm', heq]
    nlinarith [key]

end SecondBestMatch.L45Aux


open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.L45Aux

set_option linter.unusedSectionVars false
set_option linter.deprecated false
/-! ### Section lengths of a rank down-set -/

section Sec

variable {D : Set (ℝ × ℝ)}

/-- horizontal section at `σ` -/
def hsec (D : Set (ℝ × ℝ)) (σ : ℝ) : Set ℝ := {ρ | (ρ, σ) ∈ D}
/-- vertical section at `ρ` -/
def vsec (D : Set (ℝ × ℝ)) (ρ : ℝ) : Set ℝ := {σ | (ρ, σ) ∈ D}

lemma lB_nonneg (D : Set (ℝ × ℝ)) (σ : ℝ) : 0 ≤ sectionLengthBuyer D σ :=
  Real.sSup_nonneg (fun _ hx => hx.1.1.le)

lemma lS_nonneg (D : Set (ℝ × ℝ)) (ρ : ℝ) : 0 ≤ sectionLengthSeller D ρ :=
  Real.sSup_nonneg (fun _ hx => hx.1.1.le)

lemma lB_le_one (D : Set (ℝ × ℝ)) (σ : ℝ) : sectionLengthBuyer D σ ≤ 1 :=
  Real.sSup_le (fun _ hx => hx.1.2.le) zero_le_one

lemma lS_le_one (D : Set (ℝ × ℝ)) (ρ : ℝ) : sectionLengthSeller D ρ ≤ 1 :=
  Real.sSup_le (fun _ hx => hx.1.2.le) zero_le_one

lemma lB_out (hD : IsRankDownSet D) {σ : ℝ} (hσ : σ ∉ Ioo (0 : ℝ) 1) :
    sectionLengthBuyer D σ = 0 := by
  have : {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} = ∅ := by
    ext ρ; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h; exact hσ (hD.subset h).2
  unfold sectionLengthBuyer; rw [this, Real.sSup_empty]

lemma lS_out (hD : IsRankDownSet D) {ρ : ℝ} (hρ : ρ ∉ Ioo (0 : ℝ) 1) :
    sectionLengthSeller D ρ = 0 := by
  have : {σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} = ∅ := by
    ext σ; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h; exact hρ (hD.subset h).1
  unfold sectionLengthSeller; rw [this, Real.sSup_empty]

lemma le_lB (hD : IsRankDownSet D) {ρ σ : ℝ} (h : (ρ, σ) ∈ D) : ρ ≤ sectionLengthBuyer D σ :=
  le_csSup ⟨1, fun _ hx => hx.1.2.le⟩ ⟨(hD.subset h).1, h⟩

lemma le_lS (hD : IsRankDownSet D) {ρ σ : ℝ} (h : (ρ, σ) ∈ D) : σ ≤ sectionLengthSeller D ρ :=
  le_csSup ⟨1, fun _ hx => hx.1.2.le⟩ ⟨(hD.subset h).2, h⟩

lemma mem_of_lt_lB (hD : IsRankDownSet D) {ρ σ : ℝ} (h0 : 0 < ρ) (h : ρ < sectionLengthBuyer D σ) :
    (ρ, σ) ∈ D := by
  have hne : ({ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D}).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    unfold sectionLengthBuyer at h; rw [hc, Real.sSup_empty] at h; linarith
  obtain ⟨x, ⟨_, hx⟩, hρx⟩ := exists_lt_of_lt_csSup hne h
  have hs := (hD.subset hx)
  exact hD.down x σ ρ σ hx h0 hρx.le hs.2.1 le_rfl

lemma mem_of_lt_lS (hD : IsRankDownSet D) {ρ σ : ℝ} (h0 : 0 < σ) (h : σ < sectionLengthSeller D ρ) :
    (ρ, σ) ∈ D := by
  have hne : ({σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D}).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    unfold sectionLengthSeller at h; rw [hc, Real.sSup_empty] at h; linarith
  obtain ⟨x, ⟨_, hx⟩, hσx⟩ := exists_lt_of_lt_csSup hne h
  have hs := (hD.subset hx)
  exact hD.down ρ x ρ σ hx hs.1.1 le_rfl h0 hσx.le

lemma hsec_sub (hD : IsRankDownSet D) (σ : ℝ) :
    Ioo 0 (sectionLengthBuyer D σ) ⊆ hsec D σ ∧ hsec D σ ⊆ Ioc 0 (sectionLengthBuyer D σ) :=
  ⟨fun _ h => mem_of_lt_lB hD h.1 h.2, fun _ h => ⟨(hD.subset h).1.1, le_lB hD h⟩⟩

lemma vsec_sub (hD : IsRankDownSet D) (ρ : ℝ) :
    Ioo 0 (sectionLengthSeller D ρ) ⊆ vsec D ρ ∧ vsec D ρ ⊆ Ioc 0 (sectionLengthSeller D ρ) :=
  ⟨fun _ h => mem_of_lt_lS hD h.1 h.2, fun _ h => ⟨(hD.subset h).2.1, le_lS hD h⟩⟩

lemma hsec_ae (hD : IsRankDownSet D) (σ : ℝ) :
    hsec D σ =ᵐ[volume] Ioo 0 (sectionLengthBuyer D σ) := by
  obtain ⟨h1, h2⟩ := hsec_sub hD σ
  refine (ae_eq_of_subset_of_measure_ge h1 ?_ measurableSet_Ioo.nullMeasurableSet ?_).symm
  · calc volume (hsec D σ) ≤ volume (Ioc 0 (sectionLengthBuyer D σ)) := measure_mono h2
      _ = volume (Ioo 0 (sectionLengthBuyer D σ)) := by rw [Real.volume_Ioc, Real.volume_Ioo]
  · exact ne_top_of_le_ne_top (b := volume (Ioc 0 (sectionLengthBuyer D σ)))
      (by simp) (measure_mono h2)

lemma vsec_ae (hD : IsRankDownSet D) (ρ : ℝ) :
    vsec D ρ =ᵐ[volume] Ioo 0 (sectionLengthSeller D ρ) := by
  obtain ⟨h1, h2⟩ := vsec_sub hD ρ
  refine (ae_eq_of_subset_of_measure_ge h1 ?_ measurableSet_Ioo.nullMeasurableSet ?_).symm
  · calc volume (vsec D ρ) ≤ volume (Ioc 0 (sectionLengthSeller D ρ)) := measure_mono h2
      _ = volume (Ioo 0 (sectionLengthSeller D ρ)) := by rw [Real.volume_Ioc, Real.volume_Ioo]
  · exact ne_top_of_le_ne_top (b := volume (Ioc 0 (sectionLengthSeller D ρ)))
      (by simp) (measure_mono h2)

lemma lB_eq_vol (hD : IsRankDownSet D) (σ : ℝ) :
    sectionLengthBuyer D σ = (volume (hsec D σ)).toReal := by
  rw [measure_congr (hsec_ae hD σ), Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (lB_nonneg D σ)]

lemma lS_eq_vol (hD : IsRankDownSet D) (ρ : ℝ) :
    sectionLengthSeller D ρ = (volume (vsec D ρ)).toReal := by
  rw [measure_congr (vsec_ae hD ρ), Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (lS_nonneg D ρ)]

lemma measurable_lB (hD : IsRankDownSet D) : Measurable (sectionLengthBuyer D) := by
  have : sectionLengthBuyer D = fun σ => (volume (hsec D σ)).toReal := funext (lB_eq_vol hD)
  rw [this]
  exact (measurable_measure_prodMk_right (μ := volume) hD.measurable).ennreal_toReal

lemma measurable_lS (hD : IsRankDownSet D) : Measurable (sectionLengthSeller D) := by
  have : sectionLengthSeller D = fun ρ => (volume (vsec D ρ)).toReal := funext (lS_eq_vol hD)
  rw [this]
  exact (measurable_measure_prodMk_left (ν := volume) hD.measurable).ennreal_toReal

lemma lB_anti (hD : IsRankDownSet D) {σ σ' : ℝ} (h0 : 0 < σ) (h : σ ≤ σ') :
    sectionLengthBuyer D σ' ≤ sectionLengthBuyer D σ := by
  refine Real.sSup_le (fun x hx => ?_) (lB_nonneg D σ)
  exact le_lB hD (hD.down x σ' x σ hx.2 hx.1.1 le_rfl h0 h)

lemma lS_anti (hD : IsRankDownSet D) {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ ≤ ρ') :
    sectionLengthSeller D ρ' ≤ sectionLengthSeller D ρ := by
  refine Real.sSup_le (fun x hx => ?_) (lS_nonneg D ρ)
  exact le_lS hD (hD.down ρ' x ρ x hx.2 h0 h hx.1.1 le_rfl)

end Sec


/-! ### Fubini over a down-set -/

section Fub

variable {D : Set (ℝ × ℝ)}

lemma integral_D_vsec (hD : IsRankDownSet D) (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F D) :
    ∫ p in D, F p = ∫ ρ, ∫ σ in vsec D ρ, F (ρ, σ) := by
  rw [← integral_indicator hD.measurable]
  have hI : Integrable (D.indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hF.integrable_indicator hD.measurable
  rw [Measure.volume_eq_prod, integral_prod _ hI]
  congr 1; funext ρ
  have hm : MeasurableSet (vsec D ρ) := measurable_prodMk_left hD.measurable
  rw [← integral_indicator hm]
  congr 1

lemma integral_D_hsec (hD : IsRankDownSet D) (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F D) :
    ∫ p in D, F p = ∫ σ, ∫ ρ in hsec D σ, F (ρ, σ) := by
  rw [← integral_indicator hD.measurable]
  have hI : Integrable (D.indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hF.integrable_indicator hD.measurable
  rw [Measure.volume_eq_prod, integral_prod_symm _ hI]
  congr 1; funext σ
  have hm : MeasurableSet (hsec D σ) := measurable_prodMk_right hD.measurable
  rw [← integral_indicator hm]
  congr 1

lemma integrableOn_fst (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun p : ℝ × ℝ => f p.1) D := by
  refine IntegrableOn.mono_set ?_ hD.subset
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.comp_fst _

lemma integrableOn_snd (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun p : ℝ × ℝ => f p.2) D := by
  refine IntegrableOn.mono_set ?_ hD.subset
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.comp_snd _

/-- (F1) `∫_D f(ρ) = ∫ ℓ_S(ρ) f(ρ) dρ`. -/
lemma F1 (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ p in D, f p.1 = ∫ ρ, sectionLengthSeller D ρ * f ρ := by
  rw [integral_D_vsec hD _ (integrableOn_fst hD hf)]
  congr 1; funext ρ
  show ∫ _ in vsec D ρ, f ρ = _
  rw [setIntegral_const, smul_eq_mul, Measure.real, ← lS_eq_vol hD]

/-- (F2) `∫_D f(ρ) = ∫ ∫_{(0, ℓ_B(σ))} f`. -/
lemma F2 (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ p in D, f p.1 = ∫ σ, ∫ ρ in Ioo 0 (sectionLengthBuyer D σ), f ρ := by
  rw [integral_D_hsec hD _ (integrableOn_fst hD hf)]
  congr 1; funext σ
  exact setIntegral_congr_set (hsec_ae hD σ)

/-- (F3) `∫_D g(σ) = ∫ ℓ_B(σ) g(σ) dσ`. -/
lemma F3 (hD : IsRankDownSet D) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) :
    ∫ p in D, g p.2 = ∫ σ, sectionLengthBuyer D σ * g σ := by
  rw [integral_D_hsec hD _ (integrableOn_snd hD hg)]
  congr 1; funext σ
  show ∫ _ in hsec D σ, g σ = _
  rw [setIntegral_const, smul_eq_mul, Measure.real, ← lB_eq_vol hD]

/-- (F4) `∫_D g(σ) = ∫ ∫_{(0, ℓ_S(ρ))} g`. -/
lemma F4 (hD : IsRankDownSet D) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) :
    ∫ p in D, g p.2 = ∫ ρ, ∫ σ in Ioo 0 (sectionLengthSeller D ρ), g σ := by
  rw [integral_D_vsec hD _ (integrableOn_snd hD hg)]
  congr 1; funext ρ
  exact setIntegral_congr_set (vsec_ae hD ρ)

end Fub

section Scale

variable {D : Set (ℝ × ℝ)}

theorem scaled_mem {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) (p : ℝ × ℝ) :
    p ∈ (fun q : ℝ × ℝ => (t * q.1, s * q.2)) '' D ↔ (p.1 / t, p.2 / s) ∈ D := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [ht, hs] using hq
  · intro h
    refine ⟨_, h, ?_⟩
    ext <;> simp <;> field_simp

theorem scaled_down (hD : IsRankDownSet D) {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1) :
    IsRankDownSet ((fun q : ℝ × ℝ => (t * q.1, s * q.2)) '' D) := by
  have hmem := fun p => scaled_mem (D := D) ht.ne' hs.ne' p
  refine ⟨?_, ?_, ?_⟩
  · have : ((fun q : ℝ × ℝ => (t * q.1, s * q.2)) '' D) =
        (fun p : ℝ × ℝ => (p.1 / t, p.2 / s)) ⁻¹' D := by
      ext p; rw [hmem p]; rfl
    rw [this]
    exact hD.measurable.preimage ((measurable_fst.div_const t).prodMk (measurable_snd.div_const s))
  · intro p hp
    rw [hmem p] at hp
    have h := hD.subset hp
    simp only [mem_prod, mem_Ioo] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [div_pos_iff_of_pos_right ht] at h1
    rw [div_pos_iff_of_pos_right hs] at h3
    rw [div_lt_one ht] at h2
    rw [div_lt_one hs] at h4
    exact ⟨⟨h1, by linarith⟩, h3, by linarith⟩
  · intro ρ σ ρ' σ' h h1 h2 h3 h4
    rw [hmem] at h ⊢
    exact hD.down _ _ _ _ h (div_pos h1 ht) (div_le_div_of_nonneg_right h2 ht.le)
      (div_pos h3 hs) (div_le_div_of_nonneg_right h4 hs.le)

theorem scaled_lS (hD : IsRankDownSet D) {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (ρ : ℝ) :
    sectionLengthSeller ((fun q : ℝ × ℝ => (t * q.1, s * q.2)) '' D) ρ =
      s * sectionLengthSeller D (ρ / t) := by
  have hE := scaled_down hD ht ht1 hs hs1
  have hmem := fun p => scaled_mem (D := D) ht.ne' hs.ne' p
  set E := (fun q : ℝ × ℝ => (t * q.1, s * q.2)) '' D
  apply le_antisymm
  · refine Real.sSup_le (fun σ hσ => ?_) (mul_nonneg hs.le (lS_nonneg D _))
    have h := hσ.2
    rw [hmem] at h
    have := le_lS hD h
    simp only at this
    rw [div_le_iff₀ hs] at this
    linarith
  · by_contra hc
    push Not at hc
    have h0 := lS_nonneg E ρ
    set σ := (sectionLengthSeller E ρ + s * sectionLengthSeller D (ρ / t)) / 2
    have hσ0 : 0 < σ := by simp only [σ]; linarith
    have hσ1 : σ < s * sectionLengthSeller D (ρ / t) := by simp only [σ]; linarith
    have hσ2 : sectionLengthSeller E ρ < σ := by simp only [σ]; linarith
    have hin : (ρ / t, σ / s) ∈ D := by
      apply mem_of_lt_lS hD (div_pos hσ0 hs)
      rw [div_lt_iff₀ hs]; linarith
    have hinE : (ρ, σ) ∈ E := (hmem (ρ, σ)).2 hin
    have := le_lS hE hinE
    linarith

/-- integral of a function of the seller rank over a scaled down-set -/
theorem scaled_integral (hD : IsRankDownSet D) {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) :
    ∫ p in (fun q : ℝ × ℝ => (t * q.1, s * q.2)) '' D, g p.2 =
      ∫ ρ, ∫ σ in Ioo 0 (s * sectionLengthSeller D (ρ / t)), g σ := by
  rw [F4 (scaled_down hD ht ht1 hs hs1) hg]
  congr 1; funext ρ
  rw [scaled_lS hD ht ht1 hs hs1]

theorem contract_eq (α z : ℝ) :
    contractRegion α z D =
      (fun q : ℝ × ℝ => (z ^ (α / (1 + α)) * q.1, (1 - z) ^ (α / (1 + α)) * q.2)) '' D := rfl

end Scale

end SecondBestMatch.L45Aux


open MeasureTheory Set Filter Topology

namespace SecondBestMatch.L45Aux

set_option linter.unusedSectionVars false
set_option linter.deprecated false

theorem rpow_intOn {r : ℝ} (hr : -1 < r) : IntegrableOn (fun u : ℝ => u ^ r) (Ioo 0 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr)).mono_set Ioo_subset_Ioc_self

section PerL

variable {Q : ℝ → ℝ} (hQm : Measurable Q) {K : ℝ} (hQ : ∀ σ, |Q σ| ≤ K)
include hQm hQ

theorem Q_intOn (s : Set ℝ) (hs : volume s ≠ ⊤) : IntegrableOn Q s :=
  Measure.integrableOn_of_bounded (M := K) hs hQm.aestronglyMeasurable
    (Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using hQ σ)

theorem Q_ii (a b : ℝ) : IntervalIntegrable Q volume a b := by
  rw [intervalIntegrable_iff]
  exact Q_intOn hQm hQ _ (by rw [uIoc]; exact measure_Ioc_lt_top.ne)

theorem G_cont : Continuous (fun x => ∫ σ in (0:ℝ)..x, Q σ) :=
  intervalIntegral.continuous_primitive (fun a b => Q_ii hQm hQ a b) 0

theorem G_bound {x : ℝ} (hx0 : 0 ≤ x) : |∫ σ in (0:ℝ)..x, Q σ| ≤ K * x := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := Q) (C := K)
    (fun σ _ => by simpa [Real.norm_eq_abs] using hQ σ)
  simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using this

theorem K_nonneg : 0 ≤ K := le_trans (abs_nonneg _) (hQ 0)

/-- (ii) of the per-L identity -/
theorem part_ii {p : ℝ} (hp : 0 < p) {L : ℝ} (hL : 0 < L) :
    ∫ u in Ioo (0:ℝ) 1, u ^ (p - 1) * ((u * L) * Q (u * L)) =
      ∫ σ in (0:ℝ)..L, (σ / L) ^ p * Q σ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : ∀ u ∈ uIcc (0:ℝ) 1, u ^ (p - 1) * ((u * L) * Q (u * L)) =
      (fun σ => L * ((σ / L) ^ p * Q σ)) (u * L) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    show u ^ (p - 1) * ((u * L) * Q (u * L)) = L * ((u * L / L) ^ p * Q (u * L))
    rw [mul_div_cancel_right₀ u hL.ne']
    rcases hu.1.eq_or_lt with h0 | h0
    · subst h0; simp [Real.zero_rpow hp.ne']
    · rw [show u ^ p = u ^ (p - 1) * u by
        rw [← Real.rpow_add_one h0.ne']; ring_nf]
      ring
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_comp_mul_right
    (fun σ => L * ((σ / L) ^ p * Q σ)) hL.ne', intervalIntegral.integral_const_mul]
  simp only [zero_mul, one_mul, smul_eq_mul]
  field_simp

/-- (i) of the per-L identity -/
theorem part_i {p : ℝ} (hp : 0 < p) {L : ℝ} (hL : 0 < L) :
    ∫ u in Ioo (0:ℝ) 1, u ^ (p - 1) * ∫ σ in (0:ℝ)..u * L, Q σ =
      ∫ σ in (0:ℝ)..L, Q σ * ((1 - (σ / L) ^ p) / p) := by
  set k : ℝ → ℝ → ℝ := fun u σ => u ^ (p - 1) * (if σ < u * L then Q σ else 0) with hk
  have hstep1 : ∀ u ∈ Ioo (0:ℝ) 1, u ^ (p - 1) * ∫ σ in (0:ℝ)..u * L, Q σ =
      ∫ σ in Ioo (0:ℝ) L, k u σ := by
    intro u hu
    simp only [hk]
    rw [integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le (by nlinarith [hu.1]), integral_Ioc_eq_integral_Ioo]
    have : (fun σ => if σ < u * L then Q σ else 0) = (Iio (u * L)).indicator Q := by
      funext σ; simp [indicator, mem_Iio]
    rw [this, setIntegral_indicator measurableSet_Iio]
    have hs : Ioo (0:ℝ) L ∩ Iio (u * L) = Ioo 0 (u * L) := by
      ext σ; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by nlinarith [hu.2]⟩, h3⟩
    rw [hs]
  rw [setIntegral_congr_fun measurableSet_Ioo hstep1]
  have hint : Integrable (Function.uncurry k)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) L))) := by
    have hb : Integrable (fun z : ℝ × ℝ => z.1 ^ (p - 1) * K)
        ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) L))) :=
      Integrable.mul_prod (rpow_intOn (by linarith)) (integrable_const K)
    refine hb.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      simp only [hk, Function.uncurry_def]
      refine (measurable_fst.pow_const _).mul (Measurable.ite ?_ (hQm.comp measurable_snd)
        measurable_const)
      exact measurableSet_lt measurable_snd (measurable_fst.mul_const L)
    · rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
        (Eventually.of_forall fun z hz => ?_)
      simp only [hk, Function.uncurry_def, Real.norm_eq_abs]
      have hu : 0 < z.1 := hz.1.1
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.le _)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.le _)
      split_ifs
      · exact hQ _
      · simpa using K_nonneg hQm hQ
  rw [integral_integral_swap hint, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun σ hσ => ?_)
  have hσL : 0 < σ / L := div_pos hσ.1 hL
  have hσL1 : σ / L < 1 := (div_lt_one hL).2 hσ.2
  have : (fun u => k u σ) = (Ioi (σ / L)).indicator (fun u => u ^ (p - 1) * Q σ) := by
    funext u
    simp only [hk, indicator, mem_Ioi, div_lt_iff₀ hL]
    split_ifs <;> simp
  show ∫ u in Ioo (0:ℝ) 1, (fun u => k u σ) u = _
  rw [this, setIntegral_indicator measurableSet_Ioi, integral_mul_const]
  have hset : Ioo (0:ℝ) 1 ∩ Ioi (σ / L) = Ioo (σ / L) 1 := by
    ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hσL1.le,
    integral_rpow (Or.inl (by linarith))]
  simp only [sub_add_cancel, Real.one_rpow]
  ring

theorem perL {α p : ℝ} (hp : 0 < p) (hαp : α * p = 1) {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    ∫ u in Ioo (0:ℝ) 1, u ^ (p - 1) * ((∫ σ in (0:ℝ)..u * L, Q σ) + α * (u * L) * Q (u * L)) =
      α * ∫ σ in (0:ℝ)..L, Q σ := by
  rcases hL0.eq_or_lt with h0 | hL
  · subst h0; simp
  have hK := K_nonneg hQm hQ
  have hr : IntegrableOn (fun u : ℝ => u ^ (p - 1)) (Ioo 0 1) := rpow_intOn (by linarith)
  have hi1 : IntegrableOn (fun u => u ^ (p - 1) * ∫ σ in (0:ℝ)..u * L, Q σ) (Ioo 0 1) := by
    refine (hr.mul_const K).mono' ?_ ?_
    · exact ((Measurable.pow_const measurable_id _).mul
        ((G_cont hQm hQ).measurable.comp (measurable_id.mul_const L))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.1.le _)
      calc _ ≤ K * (u * L) := G_bound hQm hQ (by nlinarith [hu.1])
        _ ≤ K * 1 := by apply mul_le_mul_of_nonneg_left _ hK; nlinarith [hu.1, hu.2]
        _ = K := mul_one K
  have hi2 : IntegrableOn (fun u => u ^ (p - 1) * ((u * L) * Q (u * L))) (Ioo 0 1) := by
    refine (hr.mul_const K).mono' ?_ ?_
    · exact ((Measurable.pow_const measurable_id _).mul
        ((measurable_id.mul_const L).mul (hQm.comp (measurable_id.mul_const L)))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.1.le _)
      rw [abs_mul, abs_of_nonneg (by nlinarith [hu.1])]
      calc u * L * |Q (u * L)| ≤ 1 * K := by
            apply mul_le_mul (by nlinarith [hu.1, hu.2]) (hQ _) (abs_nonneg _) zero_le_one
        _ = K := one_mul K
  have hsplit : ∀ u, u ^ (p - 1) * ((∫ σ in (0:ℝ)..u * L, Q σ) + α * (u * L) * Q (u * L)) =
      u ^ (p - 1) * (∫ σ in (0:ℝ)..u * L, Q σ) + α * (u ^ (p - 1) * ((u * L) * Q (u * L))) := by
    intro u; ring
  simp_rw [hsplit]
  rw [integral_add hi1 (hi2.const_mul α), integral_const_mul, part_i hQm hQ hp hL,
    part_ii hQm hQ hp hL]
  have hc1 : IntervalIntegrable (fun σ => Q σ * ((1 - (σ / L) ^ p) / p)) volume 0 L := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 ?_
    refine Measure.integrableOn_of_bounded (M := K * (1 / p)) measure_Ioc_lt_top.ne ?_ ?_
    · exact (hQm.mul ((measurable_const.sub ((measurable_id.div_const L).pow_const _)).div_const
        _)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_)
      have h1 : 0 ≤ (σ / L) ^ p := Real.rpow_nonneg (div_pos hσ.1 hL).le _
      have h2 : (σ / L) ^ p ≤ 1 := Real.rpow_le_one (div_pos hσ.1 hL).le
        ((div_le_one hL).2 hσ.2) hp.le
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul (hQ σ) _ (abs_nonneg _) hK
      rw [abs_of_nonneg (div_nonneg (by linarith) hp.le)]
      exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hc2 : IntervalIntegrable (fun σ => (σ / L) ^ p * Q σ) volume 0 L := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 ?_
    refine Measure.integrableOn_of_bounded (M := 1 * K) measure_Ioc_lt_top.ne ?_ ?_
    · exact (((measurable_id.div_const L).pow_const _).mul hQm).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_)
      have h1 : 0 ≤ (σ / L) ^ p := Real.rpow_nonneg (div_pos hσ.1 hL).le _
      have h2 : (σ / L) ^ p ≤ 1 := Real.rpow_le_one (div_pos hσ.1 hL).le
        ((div_le_one hL).2 hσ.2) hp.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      exact mul_le_mul h2 (hQ σ) (abs_nonneg _) zero_le_one
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hc1 (hc2.const_mul α),
    ← intervalIntegral.integral_const_mul]
  congr 1; funext σ
  have hα : α = 1 / p := by field_simp; linarith
  rw [hα]; field_simp; ring

end PerL

/-- Beta substitution `z = 1 - u^q`. -/
theorem beta_subst {α : ℝ} (hα : 0 < α) (B : ℝ) (h : ℝ → ℝ) :
    ∫ z in Ioo (0:ℝ) 1, z ^ (α / (1 + α)) *
        (z ^ (1 / (1 + α) - 1) * (1 - z) ^ (1 / (1 + α) - 1) / B) * h ((1 - z) ^ (α / (1 + α))) =
      ∫ u in Ioo (0:ℝ) 1, ((1 + α) / α / B) * u ^ (1 / α - 1) * h u := by
  set e := α / (1 + α) with he
  set a := 1 / (1 + α) with ha
  set q := (1 + α) / α with hq
  have h1α : (0:ℝ) < 1 + α := by linarith
  have hea : e + (a - 1) = 0 := by simp only [he, ha]; field_simp; ring
  have hqe : q * e = 1 := by simp only [hq, he]; field_simp
  have hqa : q - 1 + q * (a - 1) = 1 / α - 1 := by simp only [hq, ha]; field_simp; ring
  have hq0 : 0 < q := by simp only [hq]; positivity
  have he0 : 0 < e := by simp only [he]; positivity
  set f : ℝ → ℝ := fun u => 1 - u ^ q with hf
  have himg : f '' Ioo 0 1 = Ioo 0 1 := by
    ext z; simp only [mem_image, mem_Ioo, hf]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have h1 : 0 < u ^ q := Real.rpow_pos_of_pos hu0 q
      have h2 : u ^ q < 1 := Real.rpow_lt_one hu0.le hu1 hq0
      constructor <;> linarith
    · rintro ⟨hz0, hz1⟩
      refine ⟨(1 - z) ^ e, ⟨Real.rpow_pos_of_pos (by linarith) e,
        Real.rpow_lt_one (by linarith) (by linarith) he0⟩, ?_⟩
      rw [← Real.rpow_mul (by linarith), mul_comm, hqe, Real.rpow_one]; ring
  have hinj : InjOn f (Ioo 0 1) := by
    intro u hu v hv huv
    simp only [hf] at huv
    have : u ^ q = v ^ q := by linarith
    have hu' : (u ^ q) ^ e = (v ^ q) ^ e := by rw [this]
    rwa [← Real.rpow_mul hu.1.le, ← Real.rpow_mul hv.1.le, hqe, Real.rpow_one,
      Real.rpow_one] at hu'
  have hder : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivWithinAt f (-(q * u ^ (q - 1))) (Ioo 0 1) u := by
    intro u hu
    have := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.1.ne')).const_sub 1
    exact this.hasDerivWithinAt
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
  refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
  have hu0 := hu.1
  have hw0 : 0 < u ^ q := Real.rpow_pos_of_pos hu0 q
  have hw1 : u ^ q < 1 := Real.rpow_lt_one hu0.le hu.2 hq0
  simp only [hf, smul_eq_mul, sub_sub_cancel]
  have hz : 0 < 1 - u ^ q := by linarith
  have k1 : (1 - u ^ q) ^ e * (1 - u ^ q) ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hz, hea, Real.rpow_zero]
  have k2 : (u ^ q) ^ e = u := by rw [← Real.rpow_mul hu0.le, hqe, Real.rpow_one]
  have k3 : |-(q * u ^ (q - 1))| * (u ^ q) ^ (a - 1) = q * u ^ (1 / α - 1) := by
    rw [abs_neg, abs_of_nonneg (by positivity), ← Real.rpow_mul hu0.le, mul_assoc,
      ← Real.rpow_add hu0, hqa]
  rw [k2]
  calc |-(q * u ^ (q - 1))| * ((1 - u ^ q) ^ e * ((1 - u ^ q) ^ (a - 1) * (u ^ q) ^ (a - 1) / B) * h u)
      = (|-(q * u ^ (q - 1))| * (u ^ q) ^ (a - 1)) *
          ((1 - u ^ q) ^ e * (1 - u ^ q) ^ (a - 1)) / B * h u := by ring
    _ = q / B * u ^ (1 / α - 1) * h u := by rw [k1, k3]; ring

end SecondBestMatch.L45Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.L45Aux

set_option linter.unusedSectionVars false
set_option linter.deprecated false

theorem int_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hfg : ∀ᵐ x ∂μ, f x ≤ g x) (hg : Integrable g μ) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono_ae hf hg hfg
  · rw [integral_undef hf]; exact integral_nonneg_of_ae hg0

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem real_Iic_neg (hν : IsSupportedOnUnit ν) {x : ℝ} (hx : x < 0) : ν.real (Iic x) = 0 := by
  have h0 : ν (Icc (0 : ℝ) 1)ᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_Icc).2 hν
  have : ν (Iic x) = 0 := measure_mono_null
    (show Iic x ⊆ (Icc (0:ℝ) 1)ᶜ from fun y hy hy' => by
      simp only [mem_Iic] at hy; linarith [hy'.1]) h0
  simp [Measure.real, this]

theorem real_Iic_one (hν : IsSupportedOnUnit ν) : ν.real (Iic 1) = 1 := by
  apply le_antisymm measureReal_le_one
  have : ν.real (Icc 0 1) = 1 := by
    simp [Measure.real, show ν (Icc 0 1) = 1 from hν]
  calc (1:ℝ) = ν.real (Icc 0 1) := this.symm
    _ ≤ ν.real (Iic 1) := measureReal_mono Icc_subset_Iic_self

theorem sq_bound (hν : IsSupportedOnUnit ν) (σ : ℝ) :
    0 ≤ sellerQuantile ν σ ∧ sellerQuantile ν σ ≤ 1 := by
  unfold sellerQuantile
  rcases le_or_gt σ 0 with h0 | h0
  · have : {x : ℝ | σ ≤ ν.real (Iic x)} = univ :=
      eq_univ_of_forall fun x => le_trans h0 measureReal_nonneg
    rw [this, Real.sInf_univ]; exact ⟨le_rfl, zero_le_one⟩
  rcases lt_or_ge 1 σ with h1 | h1
  · have : {x : ℝ | σ ≤ ν.real (Iic x)} = ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      linarith [measureReal_le_one (μ := ν) (s := Iic x)]
    rw [this, Real.sInf_empty]; exact ⟨le_rfl, zero_le_one⟩
  have hlow : ∀ x ∈ {x : ℝ | σ ≤ ν.real (Iic x)}, 0 ≤ x := fun x hx => by
    by_contra hneg; push Not at hneg
    simp only [mem_setOf_eq, real_Iic_neg hν hneg] at hx; linarith
  refine ⟨Real.sInf_nonneg hlow, csInf_le ⟨0, hlow⟩ ?_⟩
  show σ ≤ ν.real (Iic 1); rw [real_Iic_one hν]; exact h1

theorem sq_abs (hν : IsSupportedOnUnit ν) (σ : ℝ) : |sellerQuantile ν σ| ≤ 1 := by
  obtain ⟨h0, h1⟩ := sq_bound hν σ
  rw [abs_of_nonneg h0]; exact h1

section Main

variable (hν : IsSupportedOnUnit ν) (hfin : IsFiniteSupportLaw ν) {α : ℝ} (hα : 0 < α)
include hν hfin hα

theorem H_nonneg {u L : ℝ} (hu : 0 ≤ u) (hL : 0 ≤ L) :
    0 ≤ (∫ σ in (0:ℝ)..u * L, sellerQuantile ν σ) + α * (u * L) * sellerQuantile ν (u * L) := by
  have h1 : 0 ≤ ∫ σ in (0:ℝ)..u * L, sellerQuantile ν σ :=
    intervalIntegral.integral_nonneg (mul_nonneg hu hL) (fun σ _ => (sq_bound hν σ).1)
  have h2 := (sq_bound hν (u * L)).1
  have : 0 ≤ α * (u * L) * sellerQuantile ν (u * L) := by positivity
  linarith

theorem H_le {u L : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hL : 0 ≤ L) (hL1 : L ≤ 1) :
    (∫ σ in (0:ℝ)..u * L, sellerQuantile ν σ) + α * (u * L) * sellerQuantile ν (u * L) ≤ 1 + α := by
  have hQm := Bridge.measurable_sellerQuantile ν
  have hx : 0 ≤ u * L := mul_nonneg hu hL
  have hx1 : u * L ≤ 1 := by nlinarith
  have h1 := G_bound hQm (sq_abs hν) hx
  have h1' := le_abs_self (∫ σ in (0:ℝ)..u * L, sellerQuantile ν σ)
  have h2 := (sq_bound hν (u * L)).2
  have h3 : α * (u * L) * sellerQuantile ν (u * L) ≤ α * 1 * 1 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hx1 hα.le) h2 (sq_bound hν _).1 (by positivity)
  nlinarith

theorem H_meas : Measurable (fun p : ℝ × ℝ =>
    (∫ σ in (0:ℝ)..p.1 * p.2, sellerQuantile ν σ) + α * (p.1 * p.2) * sellerQuantile ν (p.1 * p.2)) := by
  have hQm := Bridge.measurable_sellerQuantile ν
  have hm : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := measurable_fst.mul measurable_snd
  exact ((G_cont hQm (sq_abs hν)).measurable.comp hm).add
    ((measurable_const.mul hm).mul (hQm.comp hm))

theorem H_int {D : Set (ℝ × ℝ)} (hD : IsRankDownSet D) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    Integrable (fun ρ => (∫ σ in (0:ℝ)..u * sectionLengthSeller D ρ, sellerQuantile ν σ) +
      α * (u * sectionLengthSeller D ρ) * sellerQuantile ν (u * sectionLengthSeller D ρ)) := by
  set F := fun ρ => (∫ σ in (0:ℝ)..u * sectionLengthSeller D ρ, sellerQuantile ν σ) +
      α * (u * sectionLengthSeller D ρ) * sellerQuantile ν (u * sectionLengthSeller D ρ) with hF
  have heq : F = (Ioo (0:ℝ) 1).indicator F := by
    funext ρ
    by_cases hρ : ρ ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hρ]
    · rw [indicator_of_notMem hρ]
      simp [hF, lS_out hD hρ]
  rw [heq, integrable_indicator_iff measurableSet_Ioo]
  refine Measure.integrableOn_of_bounded (M := 1 + α) (by simp [Real.volume_Ioo]) ?_ ?_
  · exact ((H_meas hν hfin hα).comp (measurable_const.prodMk (measurable_lS hD))).aestronglyMeasurable
  · refine Eventually.of_forall fun ρ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (H_nonneg hν hfin hα hu (lS_nonneg D ρ))]
    exact H_le hν hfin hα hu hu1 (lS_nonneg D ρ) (lS_le_one D ρ)

theorem rho_bound {D : Set (ℝ × ℝ)} (hD : IsRankDownSet D) {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 < s) (hs1 : s < 1) :
    ∫ p in (fun q : ℝ × ℝ => (t * q.1, s * q.2)) '' D,
        (sellerQuantile ν p.2 + α * discVirtualCost ν (sellerQuantile ν p.2)) ≤
      t * ∫ ρ in Ioo (0:ℝ) 1, ((∫ σ in (0:ℝ)..s * sectionLengthSeller D ρ, sellerQuantile ν σ) +
        α * (s * sectionLengthSeller D ρ) * sellerQuantile ν (s * sectionLengthSeller D ρ)) := by
  have hQm := Bridge.measurable_sellerQuantile ν
  have hfint : IntegrableOn
      (fun σ => sellerQuantile ν σ + α * discVirtualCost ν (sellerQuantile ν σ)) (Ioo 0 1) :=
    (Q_intOn hQm (sq_abs hν) _ (by simp [Real.volume_Ioo])).add
      (((psiQ_intOn hν hfin).mono_set Ioo_subset_Icc_self).const_mul α)
  have hsc := scaled_integral
    (g := fun σ => sellerQuantile ν σ + α * discVirtualCost ν (sellerQuantile ν σ))
    hD ht ht1 hs hs1.le hfint
  refine hsc.trans_le ?_
  set Hs := fun L => (∫ σ in (0:ℝ)..s * L, sellerQuantile ν σ) +
    α * (s * L) * sellerQuantile ν (s * L) with hHs
  have hpt : ∀ ρ, ∫ σ in Ioo 0 (s * sectionLengthSeller D (ρ / t)),
      (fun σ => sellerQuantile ν σ + α * discVirtualCost ν (sellerQuantile ν σ)) σ ≤
      Hs (sectionLengthSeller D (ρ / t)) := by
    intro ρ
    have hL0 := lS_nonneg D (ρ / t)
    have hL1 := lS_le_one D (ρ / t)
    have hx0 : 0 ≤ s * sectionLengthSeller D (ρ / t) := mul_nonneg hs.le hL0
    have hx1 : s * sectionLengthSeller D (ρ / t) < 1 := by nlinarith
    simp only
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx0,
      intervalIntegral.integral_add (Q_ii hQm (sq_abs hν) _ _)
        ((psiQ_ii hν hfin le_rfl hx1.le hx0).const_mul α),
      intervalIntegral.integral_const_mul]
    have h1 := prefix_le hν hfin ⟨hx0, hx1⟩
    have h2 := mul_le_mul_of_nonneg_left h1 hα.le
    simp only [hHs]
    linarith
  calc _ ≤ ∫ ρ, Hs (sectionLengthSeller D (ρ / t)) :=
        int_le (Eventually.of_forall hpt) ((H_int hν hfin hα hD hs.le hs1.le).comp_div ht.ne')
          (Eventually.of_forall fun ρ => H_nonneg hν hfin hα hs.le (lS_nonneg D _))
    _ = t * ∫ ρ, Hs (sectionLengthSeller D ρ) := by
        rw [Measure.integral_comp_div (fun ρ => Hs (sectionLengthSeller D ρ)) t, abs_of_pos ht,
          smul_eq_mul]
    _ = _ := by
        congr 1
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro ρ hρ
        simp [hHs, lS_out hD hρ]

theorem main (D : Set (ℝ × ℝ)) (hD : IsRankDownSet D) :
    betaExpect (1 / (1 + α)) (1 / (1 + α)) (fun z =>
        ∫ p in contractRegion α z D,
          (sellerQuantile ν p.2 + α * discVirtualCost ν (sellerQuantile ν p.2))) ≤
      gCoeff α * ∫ p in D, sellerQuantile ν p.2 := by
  have hQm := Bridge.measurable_sellerQuantile ν
  unfold betaExpect
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  set e := α / (1 + α) with he
  set a := 1 / (1 + α) with ha
  set B := betaFn a a with hB
  have he0 : 0 < e := by positivity
  have ha0 : 0 < a := by positivity
  have ha1 : -1 < a - 1 := by linarith
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one (fun z hz =>
      mul_nonneg (Real.rpow_nonneg hz.1 _) (Real.rpow_nonneg (by linarith [hz.2]) _))
  set Hf := fun u L => (∫ σ in (0:ℝ)..u * L, sellerQuantile ν σ) +
    α * (u * L) * sellerQuantile ν (u * L) with hHf
  set dens := fun z : ℝ => z ^ (a - 1) * (1 - z) ^ (a - 1) / B with hdens
  set Φ := fun u => ∫ ρ in Ioo (0:ℝ) 1, Hf u (sectionLengthSeller D ρ) with hΦ
  set W := fun z : ℝ => z ^ e * dens z with hW
  have hWint : IntegrableOn W (Ioo 0 1) := by
    have h1 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (a - 1)) volume 0 1 := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) ha1).comp_sub_left 1
      simpa using this.symm
    have h2 : IntegrableOn (fun x : ℝ => (1 - x) ^ (a - 1) / B) (Ioo 0 1) :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h1).mono_set
        Ioo_subset_Ioc_self).div_const B
    refine h2.congr_fun (fun z hz => ?_) measurableSet_Ioo
    simp only [hW, hdens]
    rw [← mul_div_assoc, ← mul_assoc, ← Real.rpow_add hz.1]
    rw [show e + (a - 1) = 0 by simp only [he, ha]; field_simp; ring, Real.rpow_zero, one_mul]
  have hd0 : ∀ z ∈ Ioo (0:ℝ) 1, 0 ≤ dens z := fun z hz =>
    div_nonneg (mul_nonneg (Real.rpow_nonneg hz.1.le _)
      (Real.rpow_nonneg (by linarith [hz.2]) _)) hB0
  have hW0 : ∀ z ∈ Ioo (0:ℝ) 1, 0 ≤ W z := fun z hz =>
    mul_nonneg (Real.rpow_nonneg hz.1.le _) (hd0 z hz)
  have hWm : Measurable W :=
    (measurable_id.pow_const _).mul (((measurable_id.pow_const _).mul
      ((measurable_const.sub measurable_id).pow_const _)).div_const _)
  have hint : Integrable (Function.uncurry fun z ρ => W z * Hf ((1 - z) ^ e) (sectionLengthSeller D ρ))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
    have hb : Integrable (fun p : ℝ × ℝ => (W p.1 * (1 + α)) * 1)
        ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
      Integrable.mul_prod (hWint.mul_const _) (integrable_const 1)
    refine hb.mono' ?_ ?_
    · exact ((hWm.comp measurable_fst).mul ((H_meas hν hfin hα).comp
        (((measurable_const.sub measurable_fst).pow_const _).prodMk
          ((measurable_lS hD).comp measurable_snd)))).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
        (Eventually.of_forall fun p hp => ?_)
      have hz := hp.1
      have hu0 : 0 ≤ (1 - p.1) ^ e := Real.rpow_nonneg (by linarith [hz.2]) _
      have hu1 : (1 - p.1) ^ e ≤ 1 :=
        Real.rpow_le_one (by linarith [hz.2]) (by linarith [hz.1]) he0.le
      simp only [Function.uncurry_def, Real.norm_eq_abs, mul_one]
      rw [abs_mul, abs_of_nonneg (hW0 _ hz),
        abs_of_nonneg (H_nonneg hν hfin hα hu0 (lS_nonneg D _))]
      exact mul_le_mul_of_nonneg_left
        (H_le hν hfin hα hu0 hu1 (lS_nonneg D _) (lS_le_one D _)) (hW0 _ hz)
  have hrho : ∀ z ∈ Ioo (0:ℝ) 1, (∫ p in contractRegion α z D,
      (sellerQuantile ν p.2 + α * discVirtualCost ν (sellerQuantile ν p.2))) * dens z ≤
      W z * Φ ((1 - z) ^ e) := by
    intro z hz
    have ht : 0 < z ^ e := Real.rpow_pos_of_pos hz.1 _
    have ht1 : z ^ e ≤ 1 := Real.rpow_le_one hz.1.le hz.2.le he0.le
    have hs : 0 < (1 - z) ^ e := Real.rpow_pos_of_pos (by linarith [hz.2]) _
    have hs1 : (1 - z) ^ e < 1 := Real.rpow_lt_one (by linarith [hz.2]) (by linarith [hz.1]) he0
    have := rho_bound hν hfin hα hD ht ht1 hs hs1
    calc _ ≤ (z ^ e * Φ ((1 - z) ^ e)) * dens z := mul_le_mul_of_nonneg_right this (hd0 z hz)
      _ = W z * Φ ((1 - z) ^ e) := by simp only [hW]; ring
  have hperρ : ∀ ρ, ∫ z in Ioo (0:ℝ) 1, W z * Hf ((1 - z) ^ e) (sectionLengthSeller D ρ) =
      gCoeff α * ∫ σ in (0:ℝ)..sectionLengthSeller D ρ, sellerQuantile ν σ := by
    intro ρ
    have h1 := beta_subst hα B (fun u => Hf u (sectionLengthSeller D ρ))
    have h2 := perL hQm (sq_abs hν) (α := α) (p := 1 / α) (by positivity) (by field_simp)
      (lS_nonneg D ρ) (lS_le_one D ρ)
    calc ∫ z in Ioo (0:ℝ) 1, W z * Hf ((1 - z) ^ e) (sectionLengthSeller D ρ)
        = ∫ u in Ioo (0:ℝ) 1, ((1 + α) / α / B) * u ^ (1 / α - 1) *
            Hf u (sectionLengthSeller D ρ) := h1
      _ = ((1 + α) / α / B) * ∫ u in Ioo (0:ℝ) 1, u ^ (1 / α - 1) *
            Hf u (sectionLengthSeller D ρ) := by
          rw [← integral_const_mul]; congr 1; funext u; ring
      _ = ((1 + α) / α / B) * (α * ∫ σ in (0:ℝ)..sectionLengthSeller D ρ, sellerQuantile ν σ) := by
          congr 1
      _ = _ := by
          show _ = (1 + α) / B * _
          rcases eq_or_ne B 0 with h | h
          · simp [h]
          · field_simp
  have hD_eq : ∫ p in D, sellerQuantile ν p.2 =
      ∫ ρ in Ioo (0:ℝ) 1, ∫ σ in (0:ℝ)..sectionLengthSeller D ρ, sellerQuantile ν σ := by
    rw [F4 hD (Q_intOn hQm (sq_abs hν) _ (by simp [Real.volume_Ioo]))]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0:ℝ) 1)]
    · refine setIntegral_congr_fun measurableSet_Ioo (fun ρ _ => ?_)
      rw [intervalIntegral.integral_of_le (lS_nonneg D ρ), integral_Ioc_eq_integral_Ioo]
    · intro ρ hρ; simp [lS_out hD hρ]
  calc _ ≤ ∫ z in Ioo (0:ℝ) 1, W z * Φ ((1 - z) ^ e) := by
        refine int_le ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hrho)) ?_ ?_
        · refine (hint.integral_prod_left).congr (Eventually.of_forall fun z => ?_)
          simp only [Function.uncurry_apply_pair, hΦ]
          rw [integral_const_mul]
        · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun z hz =>
            mul_nonneg (hW0 z hz) (setIntegral_nonneg measurableSet_Ioo fun ρ _ =>
              H_nonneg hν hfin hα (Real.rpow_nonneg (by linarith [hz.2]) _) (lS_nonneg D _)))
    _ = ∫ z in Ioo (0:ℝ) 1, ∫ ρ in Ioo (0:ℝ) 1,
          W z * Hf ((1 - z) ^ e) (sectionLengthSeller D ρ) := by
        congr 1; funext z; simp only [hΦ]; rw [integral_const_mul]
    _ = ∫ ρ in Ioo (0:ℝ) 1, ∫ z in Ioo (0:ℝ) 1,
          W z * Hf ((1 - z) ^ e) (sectionLengthSeller D ρ) := integral_integral_swap hint
    _ = ∫ ρ in Ioo (0:ℝ) 1, gCoeff α * ∫ σ in (0:ℝ)..sectionLengthSeller D ρ, sellerQuantile ν σ := by
        congr 1; funext ρ; exact hperρ ρ
    _ = gCoeff α * ∫ p in D, sellerQuantile ν p.2 := by rw [integral_const_mul, hD_eq]

end Main

end SecondBestMatch.L45Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE SecondBestMatch in
theorem solution (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : IsSupportedOnUnit ν)
    (hfin : IsFiniteSupportLaw ν) (D : Set (ℝ × ℝ)) (hD : IsRankDownSet D) (α : ℝ) (hα : 0 < α) :
    betaExpect (1 / (1 + α)) (1 / (1 + α)) (fun z =>
        ∫ p in contractRegion α z D,
          (sellerQuantile ν p.2 + α * discVirtualCost ν (sellerQuantile ν p.2))) ≤
      gCoeff α * ∫ p in D, sellerQuantile ν p.2 :=
  SecondBestMatch.L45Aux.main hν hfin hα D hD
