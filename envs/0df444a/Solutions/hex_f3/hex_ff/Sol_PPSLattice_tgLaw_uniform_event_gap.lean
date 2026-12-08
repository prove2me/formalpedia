-- Prove2me | solution 1 for PPSLattice.tgLaw_uniform_event_gap
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:34:11.705536+00:00
-- url     : https://prove2.me/submissions/e2a5c5cf-e78b-4e6e-8838-090dc39029a1

import Definitions.hex_07.hex_2f.Def_PPSLattice_round2
import Mathlib
import Definitions.hex_7f.hex_28.Def_PPSLattice_tgLaw
import Definitions.hex_af.hex_4c.Def_PPSLattice_uniformZq

open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

private theorem round2_nat_iff (q x : ℕ) (hq : 0 < q) (hx : x < q) :
    (4*x + q) / (2*q) % 2 = 1 ↔ q ≤ 4*x ∧ 4*x < 3*q := by
  have hpos : 0 < 2*q := by omega
  have hquot3 : (4*x + q) / (2*q) < 3 := by
    apply (Nat.div_lt_iff_lt_mul hpos).2
    omega
  have hlow : 1 ≤ (4*x + q) / (2*q) ↔ q ≤ 4*x := by
    rw [Nat.le_div_iff_mul_le hpos]
    omega
  have hhigh : (4*x + q) / (2*q) < 2 ↔ 4*x < 3*q := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    omega
  have hbit (v : ℕ) (hv : v < 3) : v % 2 = 1 ↔ 1 ≤ v ∧ v < 2 := by omega
  rw [hbit _ hquot3, hlow, hhigh]

private def roundedIndices (q : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun x => (4*x.val + q) / (2*q) % 2 = 1

private theorem roundedIndices_card (q : ℕ) (hq : 0 < q) :
    (roundedIndices q).card = (3*q+3)/4 - (q+3)/4 := by
  let e : Fin q ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hset : (roundedIndices q).map e = Finset.Ico ((q+3)/4) ((3*q+3)/4) := by
    ext x
    rw [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      simp only [roundedIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h := (round2_nat_iff q i.val hq i.isLt).mp hi
      change (q+3)/4 ≤ i.val ∧ i.val < (3*q+3)/4
      omega
    · rintro ⟨h0,h1⟩
      have hx : x < q := by omega
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      simp only [roundedIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (round2_nat_iff q x hq hx).2 (by omega)
  rw [← Finset.card_map e, hset, Nat.card_Ico]

private theorem roundedIndices_balance (q : ℕ) (hq : 0 < q) :
    |(2 : ℤ) * (roundedIndices q).card - q| ≤ 1 := by
  rw [roundedIndices_card q hq, abs_le]
  omega

private theorem round_fin_point (q : ℕ) (hq : 0 < q) [NeZero q] :
    (((PMF.uniformOfFintype (Fin q)).map fun x =>
      round2 (q := q) (x.val : ZMod q)) true).toReal =
      ((roundedIndices q).card : ℝ) / q := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  rw [PMF.map_apply, tsum_fintype]
  have hf (x : Fin q) : round2 (q := q) (x.val : ZMod q) =
      decide ((4*x.val + q) / (2*q) % 2 = 1) := by
    simp [round2, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
  simp only [hf, PMF.uniformOfFintype_apply, Fintype.card_fin, eq_comm (a := true), decide_eq_true_eq]
  rw [← Finset.sum_filter]
  simp [roundedIndices, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv]

/-- Rounding a uniform field representative differs from a fair bit by at most
one half divided by the modulus in each Boolean acceptance probability. -/
theorem round2_uniform_bias (q : ℕ) (hq : 0 < q) [NeZero q] [Nonempty (Fin q)] :
    |(((PMF.uniformOfFintype (Fin q)).map fun x =>
      round2 (q := q) (x.val : ZMod q)) true).toReal - 1/2| ≤ 1 / (2 * (q : ℝ)) := by
  rw [round_fin_point q hq]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbal : |(2 : ℝ) * (roundedIndices q).card - q| ≤ 1 := by
    exact_mod_cast roundedIndices_balance q hq
  have halg : ((roundedIndices q).card : ℝ) / q - 1/2 =
      (2 * (roundedIndices q).card - (q : ℝ)) / (2 * q) := by
    field_simp
  rw [halg, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2*q)]
  exact div_le_div_of_nonneg_right hbal (by positivity)


/-- Integer guard bands in the definition of the construction's tag distribution. -/
noncomputable def roundingGuardBands (q B : ℕ) : Finset ℤ :=
  Finset.Icc (-((q / 4 : ℕ) : ℤ) - B) (-((q / 4 : ℕ) : ℤ) + B) ∪
    Finset.Icc (((q / 4 : ℕ) : ℤ) - B) (((q / 4 : ℕ) : ℤ) + B)

private theorem round_region_shift (q B x δ : ℤ) (hq : 4*B+2 < q) (hB : 0 ≤ B)
    (hx0 : 0 ≤ x) (hxq : x < q) (hδ : |δ| ≤ B)
    (hlo : ¬ (q/4-B ≤ x ∧ x ≤ q/4+B))
    (hhi : ¬ (q-q/4-B ≤ x ∧ x ≤ q-q/4+B)) :
    (q ≤ 4*((x+δ)%q) ∧ 4*((x+δ)%q) < 3*q) ↔ (q ≤ 4*x ∧ 4*x < 3*q) := by
  rw [abs_le] at hδ
  by_cases hlow : x + δ < 0
  · have hred : (x+δ)%q = x+δ+q := by
      rw [← Int.add_emod_right (x+δ) q, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hred]
    omega
  · by_cases hhigh : q ≤ x+δ
    · have hred : (x+δ)%q = x+δ-q := by
        rw [← Int.sub_emod_right (x+δ) q, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hred]
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega

/-- Adding a bounded integer perturbation leaves the rounded tag unchanged
whenever its representative avoids the exact guard bands of Construction 4.6. -/
theorem round2_unchanged_away_from_guards {q B : ℕ} [NeZero q]
    (hq : 4*B+2 < q) (z : ZMod q) (δ : ℤ) (hδ : |δ| ≤ (B : ℤ))
    (hGood : ∀ w ∈ roundingGuardBands q B, w % (q : ℤ) ≠ (z.val : ℤ)) :
    round2 (z + (δ : ZMod q)) = round2 z := by
  have hqZ : (4:ℤ)*B+2 < q := by exact_mod_cast hq
  have hqPos : 0 < q := by omega
  have hval : (z.val : ℤ) < q := by exact_mod_cast ZMod.val_lt z
  have hzmod : (z.val : ℤ) % (q : ℤ) = z.val :=
    Int.emod_eq_of_lt (by positivity) hval
  have hcastDiv : ((q/4 : ℕ) : ℤ) = (q : ℤ)/4 := by norm_cast
  have hlo : ¬ ((q : ℤ)/4-B ≤ z.val ∧ (z.val : ℤ) ≤ (q : ℤ)/4+B) := by
    intro hclose
    have hm : (z.val : ℤ) ∈ roundingGuardBands q B := by
      unfold roundingGuardBands
      exact Finset.mem_union_right _ (Finset.mem_Icc.mpr (by rw [hcastDiv]; exact hclose))
    exact hGood _ hm hzmod
  have hhi : ¬ ((q : ℤ)-(q : ℤ)/4-B ≤ z.val ∧ (z.val : ℤ) ≤ (q : ℤ)-(q : ℤ)/4+B) := by
    intro hclose
    have hm : (z.val : ℤ)-q ∈ roundingGuardBands q B := by
      unfold roundingGuardBands
      apply Finset.mem_union_left
      apply Finset.mem_Icc.mpr
      rw [hcastDiv]
      omega
    exact hGood _ hm (by rw [Int.sub_emod_right, hzmod])
  have hshift : ((z + (δ : ZMod q)).val : ℤ) = ((z.val : ℤ) + δ) % q := by
    rw [← ZMod.val_intCast ((z.val : ℤ) + δ), Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have hround (y : ZMod q) : round2 y = true ↔ (q : ℤ) ≤ 4*(y.val : ℤ) ∧ 4*(y.val : ℤ) < 3*(q : ℤ) := by
    unfold round2
    rw [decide_eq_true_eq, round2_nat_iff q y.val hqPos (ZMod.val_lt y)]
    norm_cast
  apply Bool.eq_iff_iff.mpr
  rw [hround,hround,hshift]
  exact round_region_shift _ _ _ _ hqZ (by positivity) (by positivity) hval hδ hlo hhi

end PPSLattice

namespace PPSLattice

/-- The acceptance probability of a Boolean test under a finite uniform law is its
accepting cardinality divided by the total cardinality. -/
theorem uniformFinset_test_probability {α : Type} (s : Finset α) (hs : s.Nonempty)
    (test : α → Bool) :
    (((PMF.uniformOfFinset s hs).map test) true).toReal =
      ((s.filter fun x => test x = true).card : ℝ) / s.card := by
  classical
  let accepted := s.filter fun x => test x = true
  rw [PMF.map_apply]
  rw [tsum_eq_sum (s := accepted)]
  · have hs' (x : α) (hx : x ∈ accepted) :
        PMF.uniformOfFinset s hs x = (s.card : ℝ≥0∞)⁻¹ := by
      rw [PMF.uniformOfFinset_apply, if_pos (Finset.mem_filter.mp hx).1]
    have hsum :
        (∑ x ∈ accepted, if true = test x then PMF.uniformOfFinset s hs x else 0) =
          ∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [if_pos (Finset.mem_filter.mp hx).2.symm, hs' x hx]
    have hrewrite : (∑ x ∈ accepted, if true = test x
          then PMF.uniformOfFinset s hs x else 0).toReal =
          (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := congrArg ENNReal.toReal hsum
    calc
      _ = (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := by
        convert hrewrite using 1
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        have htest := (Finset.mem_filter.mp hx).2.symm
        simp only [if_pos htest]
      _ = _ := by
        simp [accepted,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,
          ENNReal.toReal_inv,div_eq_mul_inv]
  · intro x h
    split
    · rename_i htest
      have hn : x ∉ s := fun hmem => h (Finset.mem_filter.mpr ⟨hmem,htest.symm⟩)
      rw [PMF.uniformOfFinset_apply, if_neg hn]
    · rfl

/-- Restricting a uniform law to a nonempty subset changes each Boolean acceptance
probability by at most the discarded fraction. -/
theorem uniformFinset_subset_bias {α : Type} [DecidableEq α] (s t : Finset α)
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) (test : α → Bool) :
    |(((PMF.uniformOfFinset s hs).map test) true).toReal -
        (((PMF.uniformOfFinset t ht).map test) true).toReal| ≤
      ((t.card : ℝ) - s.card) / t.card := by
  classical
  let sf := s.filter fun x => test x = true
  let tf := t.filter fun x => test x = true
  have hsub : sf ⊆ tf := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hst (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hdiff : tf \ sf ⊆ t \ s := by
    intro x hx
    have hh := Finset.mem_sdiff.mp hx
    have hm := Finset.mem_filter.mp hh.1
    exact Finset.mem_sdiff.mpr ⟨hm.1, fun h => hh.2 (Finset.mem_filter.mpr ⟨h,hm.2⟩)⟩
  have sf_pos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have tf_pos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hCard : (s.card : ℝ) ≤ t.card := by exact_mod_cast Finset.card_le_card hst
  have hWidth : (sf.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hLo : (sf.card : ℝ) ≤ tf.card := by exact_mod_cast Finset.card_le_card hsub
  have hB : (tf.card : ℝ) - sf.card ≤ (t.card : ℝ) - s.card := by
    have h : ((tf \ sf).card : ℝ) ≤ (t \ s).card := by
      exact_mod_cast Finset.card_le_card hdiff
    have hNum : ((tf \ sf).card : ℝ) + sf.card = tf.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    have hDen : ((t \ s).card : ℝ) + s.card = t.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
    linarith
  rw [uniformFinset_test_probability s hs test,uniformFinset_test_probability t ht test]
  change |(sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card| ≤ _
  have hfirst : 0 ≤ (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hCard)
  have hfirst_le : (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) ≤
      (t.card : ℝ)-s.card :=
    mul_le_of_le_one_left (sub_nonneg.mpr hCard) ((div_le_one sf_pos).2 hWidth)
  have hsecond : 0 ≤ (tf.card : ℝ)-sf.card := sub_nonneg.mpr hLo
  have he :
      (sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card =
        ((sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) - ((tf.card : ℝ)-sf.card)) / t.card := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos tf_pos]
  apply div_le_div_of_nonneg_right _ tf_pos.le
  rw [abs_le]
  constructor <;> linarith

end PPSLattice

namespace PPSLattice

private noncomputable def removedTags (q B : ℕ) : Finset ℕ :=
  (roundingGuardBands q B).image fun z => (z % (q : ℤ)).toNat

private noncomputable def allowedTags (q B : ℕ) : Finset ℕ :=
  (Finset.range q) \ removedTags q B

private theorem removedTags_card_le (q B : ℕ) : (removedTags q B).card ≤ 4*B+2 := by
  classical
  unfold removedTags
  apply Finset.card_image_le.trans
  unfold roundingGuardBands
  refine le_trans (Finset.card_union_le _ _) ?_
  simp only [Int.card_Icc]
  omega

private theorem removedTags_subset {q B : ℕ} (hq : 0 < q) :
    removedTags q B ⊆ Finset.range q := by
  classical
  intro x hx
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
  apply Finset.mem_range.mpr
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have h0 := Int.emod_nonneg z hqZ.ne'
  have hq' := Int.emod_lt_of_pos z hqZ
  omega

private theorem mem_allowedTags_iff {q B x : ℕ} (hq : 0 < q) :
    x ∈ allowedTags q B ↔
      x < q ∧ ∀ z ∈ roundingGuardBands q B, z % (q : ℤ) ≠ (x : ℤ) := by
  classical
  unfold allowedTags
  rw [Finset.mem_sdiff, Finset.mem_range]
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  constructor
  · rintro ⟨hx,hmem⟩
    refine ⟨hx, ?_⟩
    intro z hz he
    apply hmem
    apply Finset.mem_image.mpr
    exact ⟨z,hz,by simp [he]⟩
  · rintro ⟨hx,hforall⟩
    refine ⟨hx, ?_⟩
    intro hmem
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hmem
    exact hforall z hz (Int.toNat_of_nonneg (Int.emod_nonneg z hqZ.ne')).symm

private theorem allowedTags_nonempty {q B : ℕ} (hq : 4*B+2 < q) :
    (allowedTags q B).Nonempty := by
  have hSubset := removedTags_subset (q := q) (B := B) (by omega)
  have hPart := Finset.card_sdiff_add_card_eq_card hSubset
  have hSize := removedTags_card_le q B
  rw [Finset.card_range] at hPart
  exact Finset.card_pos.mp (by unfold allowedTags; omega)

private theorem tgLaw_eq_uniform_allowed {q B : ℕ} (hq : 4*B+2 < q) :
    tgLaw q B = (PMF.uniformOfFinset (allowedTags q B) (allowedTags_nonempty hq)).map
      (fun x : ℕ => (x : ZMod q)) := by
  classical
  have he : (Finset.range q).filter
      (fun v : ℕ => ∀ z ∈ roundingGuardBands q B, z % (q : ℤ) ≠ (v : ℤ)) = allowedTags q B := by
    ext x
    rw [Finset.mem_filter, Finset.mem_range, mem_allowedTags_iff (by omega)]
  unfold tgLaw
  change (MinSumClust.unifOr ((Finset.range q).filter
    (fun v : ℕ => ∀ z ∈ roundingGuardBands q B, z % (q : ℤ) ≠ (v : ℤ))) 0).map _ = _
  rw [he, MinSumClust.unifOr, dif_pos (allowedTags_nonempty hq)]

/-- Every supported tag stays on its side of the rounding threshold after an
integer perturbation with absolute value at most the guard width. -/
theorem tgLaw_rounding_stable {q B : ℕ} [NeZero q] (hq : 4*B+2 < q) (z : ZMod q)
    (hz : z ∈ (tgLaw q B).support) (δ : ℤ) (hδ : |δ| ≤ (B : ℤ)) :
    round2 (z + (δ : ZMod q)) = round2 z := by
  rw [tgLaw_eq_uniform_allowed hq, PMF.support_map,
    PMF.support_uniformOfFinset (allowedTags_nonempty hq)] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨hxq,hguard⟩ := (mem_allowedTags_iff (by omega)).mp hx
  apply round2_unchanged_away_from_guards hq _ δ hδ
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hxq] using hguard

/-- Excluding the two guard bands changes the acceptance probability of any
test of a tag residue by at most the discarded proportion. -/
theorem _root_.solution {q B : ℕ} (hq : 4*B+2 < q) (test : ZMod q → Bool) :
    |(((tgLaw q B).map test) true).toReal - (((uniformZq q).map test) true).toReal| ≤
      (4*(B : ℝ)+2)/q := by
  classical
  have hRange : (Finset.range q).Nonempty := by
    exact Finset.card_pos.mp (by rw [Finset.card_range]; omega)
  have hSubset : allowedTags q B ⊆ Finset.range q := Finset.sdiff_subset
  rw [tgLaw_eq_uniform_allowed hq, uniformZq, MinSumClust.unifOr, dif_pos hRange,
    PMF.map_comp, PMF.map_comp]
  have hh := uniformFinset_subset_bias (allowedTags q B) (Finset.range q)
    (allowedTags_nonempty hq) hRange hSubset (test ∘ fun x : ℕ => (x : ZMod q))
  rw [Finset.card_range] at hh
  apply hh.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hPart := Finset.card_sdiff_add_card_eq_card
    (removedTags_subset (q := q) (B := B) (by omega))
  rw [Finset.card_range] at hPart
  have hPartR : ((removedTags q B).card : ℝ) + (allowedTags q B).card = q := by
    rw [add_comm]
    exact_mod_cast hPart
  have hBoundR : ((removedTags q B).card : ℝ) ≤ 4*(B : ℝ)+2 := by
    exact_mod_cast removedTags_card_le q B
  linarith

end PPSLattice

#print axioms solution
