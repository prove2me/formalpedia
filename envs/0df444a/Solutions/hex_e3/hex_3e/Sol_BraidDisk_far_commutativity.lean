-- Prove2me | solution 1 for BraidDisk.far_commutativity
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T02:46:55.0338+00:00
-- url     : https://prove2.me/submissions/cd6577d9-27b2-4530-b81a-7c2d055738a0

import Mathlib
import Definitions.hex_2e.hex_8c.Def_BraidDisk_eBraid

namespace Sol_BD_far_commutativity

open scoped unitInterval
open Set BraidDisk

/-- Linear interpolation between the two half-cube compressions. -/
theorem warp_mem (t z : I) :
    (1 - (t : ℝ)) * ((isoDouble z : I) : ℝ) + (t : ℝ) * ((isoDoubleSub z : I) : ℝ)
      ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a0, a1⟩ := (isoDouble z).2
  obtain ⟨b0, b1⟩ := (isoDoubleSub z).2
  obtain ⟨t0, t1⟩ := t.2
  constructor
  · have := mul_nonneg (sub_nonneg.2 t1) a0
    have := mul_nonneg t0 b0
    linarith
  · have := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 t1)
    have := mul_le_mul_of_nonneg_left b1 t0
    nlinarith

noncomputable def warp (t z : I) : I :=
  ⟨(1 - (t : ℝ)) * ((isoDouble z : I) : ℝ) + (t : ℝ) * ((isoDoubleSub z : I) : ℝ),
    warp_mem t z⟩

theorem warp_continuous : Continuous (fun p : I × I => warp p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (isoDouble_continuous.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (isoDoubleSub_continuous.comp continuous_snd)))

theorem warp_symm_continuous :
    Continuous (fun p : I × I => warp (unitInterval.symm p.1) p.2) :=
  warp_continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)

theorem warp_zero_left (z : I) : warp 0 z = isoDouble z :=
  Subtype.ext (by simp [warp])

theorem warp_one_left (z : I) : warp 1 z = isoDoubleSub z :=
  Subtype.ext (by simp [warp])

theorem warp_at_zero (t : I) : warp t 0 = 0 := by
  refine Subtype.ext ?_
  simp [warp, isoDouble_zero, isoDoubleSub_zero]

theorem warp_at_one (t : I) : warp t 1 = 1 := by
  refine Subtype.ext ?_
  simp [warp, isoDouble_one, isoDoubleSub_one]

/-- Normalised projection coordinate. -/
theorem lin_coord (n : ℕ) (a b : ℕ) (s : ℝ) :
    ((1 - s) * (((a : ℝ) + 1) / ((n : ℝ) + 1)) + s * (((b : ℝ) + 1) / ((n : ℝ) + 1)))
      * ((n : ℝ) + 1) - 1 = (1 - s) * a + s * b := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Position of strand `k` of `σ_i` in the faithful projection, normalised. -/
theorem coord_pair (n : ℕ) (i : Fin (n - 1)) (k : Fin n) (s : I)
    (hk : k = embed n i ∨ k = iSucc n i) :
    (i : ℝ) ≤ (eStrand n i k s).2 * ((n : ℝ) + 1) - 1 ∧
      (eStrand n i k s).2 * ((n : ℝ) + 1) - 1 ≤ (i : ℝ) + 1 := by
  obtain ⟨s0, s1⟩ := s.2
  rcases hk with rfl | rfl
  · rw [eStrand_embed_snd]
    have := lin_coord n (embed n i) (iSucc n i) (s : ℝ)
    simp only [anchor] at this ⊢
    rw [this]
    simp only [embed, iSucc]
    push_cast
    constructor <;> nlinarith
  · rw [eStrand_iSucc_snd]
    have := lin_coord n (iSucc n i) (embed n i) (s : ℝ)
    simp only [anchor] at this ⊢
    rw [this]
    simp only [embed, iSucc]
    push_cast
    constructor <;> nlinarith

theorem coord_other (n : ℕ) (i : Fin (n - 1)) (k : Fin n) (s : I)
    (hk : ¬(k = embed n i ∨ k = iSucc n i)) :
    (eStrand n i k s).2 * ((n : ℝ) + 1) - 1 = (k : ℝ) := by
  push Not at hk
  rw [eStrand_other n i hk.1 hk.2]
  simp only [anchor]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem pair_iff (n : ℕ) (i : Fin (n - 1)) (k : Fin n) :
    (k = embed n i ∨ k = iSucc n i) ↔ ((k : ℕ) = i ∨ (k : ℕ) = i + 1) := by
  simp only [Fin.ext_iff, embed, iSucc]

/-- A strand of the `i`-pair under `σ_i` never meets a strand outside the `i`-pair
under `σ_j`, when `|i - j| ≥ 2`. -/
theorem cross_ne (n : ℕ) (i j : Fin (n - 1)) (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
    (k l : Fin n) (hk : k = embed n i ∨ k = iSucc n i)
    (hl : ¬(l = embed n i ∨ l = iSucc n i)) (s s' : I) :
    eStrand n i k s ≠ eStrand n j l s' := by
  intro hc
  have hy := congrArg (fun p : ℝ × ℝ => p.2 * ((n : ℝ) + 1) - 1) hc
  obtain ⟨c1, c2⟩ := coord_pair n i k s hk
  by_cases hlj : l = embed n j ∨ l = iSucc n j
  · obtain ⟨d1, d2⟩ := coord_pair n j l s' hlj
    rcases hij with h | h
    · have : ((i : ℕ) : ℝ) + 2 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have : ((j : ℕ) : ℝ) + 2 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      linarith
  · rw [coord_other n j l s' hlj] at hy
    rw [hy] at c1 c2
    have e1 : (i : ℕ) ≤ (l : ℕ) := by exact_mod_cast c1
    have e2 : (l : ℕ) ≤ (i : ℕ) + 1 := by exact_mod_cast c2
    rw [pair_iff] at hl
    omega

/-- The isotopy family: the `i`-pair follows `σ_i` with timing `warp t`, all other
strands follow `σ_j` with the complementary timing. -/
noncomputable def fam (n : ℕ) (i j : Fin (n - 1)) (t : I) (k : Fin n) (z : I) : ℝ × ℝ :=
  if k = embed n i ∨ k = iSucc n i then eStrand n i k (warp t z)
  else eStrand n j k (warp (unitInterval.symm t) z)

theorem symm_zero' : unitInterval.symm 0 = 1 := unitInterval.symm_zero
theorem symm_one' : unitInterval.symm 1 = 0 := unitInterval.symm_one

theorem far_isotopic (n : ℕ) (i j : Fin (n - 1))
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Isotopic (concat (eBraid n i) (eBraid n j)) (concat (eBraid n j) (eBraid n i)) := by
  -- disjointness of the two index pairs
  have nj : ∀ k : Fin n, (k = embed n i ∨ k = iSucc n i) → ¬(k = embed n j ∨ k = iSucc n j) := by
    intro k hk hk'
    rw [pair_iff] at hk hk'
    omega
  have swi_mem : ∀ k : Fin n, (k = embed n i ∨ k = iSucc n i) →
      (Equiv.swap (embed n i) (iSucc n i) k = embed n i ∨
        Equiv.swap (embed n i) (iSucc n i) k = iSucc n i) := by
    intro k hk
    rcases hk with rfl | rfl
    · right; exact Equiv.swap_apply_left _ _
    · left; exact Equiv.swap_apply_right _ _
  have swj_mem : ∀ k : Fin n, (k = embed n j ∨ k = iSucc n j) →
      (Equiv.swap (embed n j) (iSucc n j) k = embed n j ∨
        Equiv.swap (embed n j) (iSucc n j) k = iSucc n j) := by
    intro k hk
    rcases hk with rfl | rfl
    · right; exact Equiv.swap_apply_left _ _
    · left; exact Equiv.swap_apply_right _ _
  have swj_fix : ∀ k : Fin n, ¬(k = embed n j ∨ k = iSucc n j) →
      Equiv.swap (embed n j) (iSucc n j) k = k := by
    intro k hk
    push Not at hk
    exact Equiv.swap_apply_of_ne_of_ne hk.1 hk.2
  have swi_fix : ∀ k : Fin n, ¬(k = embed n i ∨ k = iSucc n i) →
      Equiv.swap (embed n i) (iSucc n i) k = k := by
    intro k hk
    push Not at hk
    exact Equiv.swap_apply_of_ne_of_ne hk.1 hk.2
  have other_i : ∀ k : Fin n, ¬(k = embed n i ∨ k = iSucc n i) → ∀ s : I,
      eStrand n i k s = anchor n k := by
    intro k hk s
    push Not at hk
    exact eStrand_other n i hk.1 hk.2 s
  have other_j : ∀ k : Fin n, ¬(k = embed n j ∨ k = iSucc n j) → ∀ s : I,
      eStrand n j k s = anchor n k := by
    intro k hk s
    push Not at hk
    exact eStrand_other n j hk.1 hk.2 s
  -- swap_j maps the complement of the i-pair into itself
  have swj_out : ∀ k : Fin n, ¬(k = embed n i ∨ k = iSucc n i) →
      ¬(Equiv.swap (embed n j) (iSucc n j) k = embed n i ∨
        Equiv.swap (embed n j) (iSucc n j) k = iSucc n i) := by
    intro k hk
    by_cases hkj : k = embed n j ∨ k = iSucc n j
    · intro hc
      exact nj _ hc (swj_mem k hkj)
    · rw [swj_fix k hkj]; exact hk
  have hπ : (concat (eBraid n i) (eBraid n j)).π = (concat (eBraid n j) (eBraid n i)).π := by
    simp only [concat_π, eBraid_π]
    ext k
    show (Equiv.swap (embed n j) (iSucc n j) (Equiv.swap (embed n i) (iSucc n i) k) : ℕ)
      = (Equiv.swap (embed n i) (iSucc n i) (Equiv.swap (embed n j) (iSucc n j) k) : ℕ)
    by_cases hk : k = embed n i ∨ k = iSucc n i
    · rw [swj_fix _ (nj _ (swi_mem k hk)), swj_fix k (nj k hk)]
    · rw [swi_fix k hk, swi_fix _ (swj_out k hk)]
  refine ⟨hπ, ⟨⟨fam n i j, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro k
    by_cases hk : k = embed n i ∨ k = iSucc n i
    · simp only [fam, if_pos hk]
      exact (eStrand_continuous n i k).comp warp_continuous
    · simp only [fam, if_neg hk]
      exact (eStrand_continuous n j k).comp warp_symm_continuous
  · intro t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = embed n i ∨ k = iSucc n i
      · simp only [fam, if_pos hk, warp_at_zero]; exact eStrand_at_zero n i k
      · simp only [fam, if_neg hk, warp_at_zero]; exact eStrand_at_zero n j k
    · intro k
      simp only [concat_π, eBraid_π, Equiv.trans_apply]
      by_cases hk : k = embed n i ∨ k = iSucc n i
      · simp only [fam, if_pos hk, warp_at_one]
        rw [eStrand_at_one n i k, swj_fix _ (nj _ (swi_mem k hk))]
      · simp only [fam, if_neg hk, warp_at_one]
        rw [eStrand_at_one n j k, swi_fix k hk]
    · intro k
      by_cases hk : k = embed n i ∨ k = iSucc n i
      · exact ((eStrand_continuous n i k).comp
          (warp_continuous.comp ((continuous_const (y := t)).prodMk continuous_id))).congr
          fun z => by simp only [Function.comp, fam, if_pos hk, id]
      · exact ((eStrand_continuous n j k).comp
          (warp_symm_continuous.comp ((continuous_const (y := t)).prodMk continuous_id))).congr
          fun z => by simp only [Function.comp, fam, if_neg hk, id]
    · intro k z
      by_cases hk : k = embed n i ∨ k = iSucc n i
      · simp only [fam, if_pos hk]
        exact (eBraid n i).cond.2.2.2.1 k (warp t z)
      · simp only [fam, if_neg hk]
        exact (eBraid n j).cond.2.2.2.1 k (warp (unitInterval.symm t) z)
    · intro s k l hkl
      by_cases hk : k = embed n i ∨ k = iSucc n i
      · by_cases hl : l = embed n i ∨ l = iSucc n i
        · simp only [fam, if_pos hk, if_pos hl]
          exact eStrand_disjoint n i _ hkl
        · simp only [fam, if_pos hk, if_neg hl]
          exact cross_ne n i j hij k l hk hl _ _
      · by_cases hl : l = embed n i ∨ l = iSucc n i
        · simp only [fam, if_neg hk, if_pos hl]
          exact fun hc => cross_ne n i j hij l k hl hk _ _ hc.symm
        · simp only [fam, if_neg hk, if_neg hl]
          exact eStrand_disjoint n j _ hkl
  · intro k z
    simp only [concat_strand, eBraid_π]
    show fam n i j 0 k z = _
    by_cases hk : k = embed n i ∨ k = iSucc n i
    · simp only [fam, if_pos hk, warp_zero_left]
      split_ifs with hz
      · rfl
      · push Not at hz
        rw [isoDouble_one_of_ge z hz.le]
        show eStrand n i k 1 = eStrand n j _ _
        rw [eStrand_at_one n i k, other_j _ (nj _ (swi_mem k hk))]
    · simp only [fam, if_neg hk, symm_zero', warp_one_left]
      split_ifs with hz
      · rw [isoDoubleSub_zero_of_le z hz]
        show eStrand n j k 0 = eStrand n i k _
        rw [eStrand_at_zero, other_i k hk]
      · show eStrand n j k _ = eStrand n j _ _
        rw [swi_fix k hk]
  · intro k z
    simp only [concat_strand, eBraid_π]
    show fam n i j 1 k z = _
    by_cases hk : k = embed n i ∨ k = iSucc n i
    · simp only [fam, if_pos hk, warp_one_left]
      split_ifs with hz
      · rw [isoDoubleSub_zero_of_le z hz]
        show eStrand n i k 0 = eStrand n j k _
        rw [eStrand_at_zero, other_j k (nj k hk)]
      · show eStrand n i k _ = eStrand n i _ _
        rw [swj_fix k (nj k hk)]
    · simp only [fam, if_neg hk, symm_one', warp_zero_left]
      split_ifs with hz
      · rfl
      · push Not at hz
        rw [isoDouble_one_of_ge z hz.le]
        show eStrand n j k 1 = eStrand n i _ _
        rw [eStrand_at_one n j k, other_i _ (swj_out k hk)]

end Sol_BD_far_commutativity

open Sol_BD_far_commutativity in
theorem solution (n : ℕ) (i j : Fin (n - 1)) (h : 2 ≤ |(i : ℤ) - (j : ℤ)|) :
    BraidDisk.braidClass (BraidDisk.eBraid n i) * BraidDisk.braidClass (BraidDisk.eBraid n j)
      = BraidDisk.braidClass (BraidDisk.eBraid n j) * BraidDisk.braidClass (BraidDisk.eBraid n i) := by
  have hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
    rcases le_abs'.1 h with h1 | h1 <;> omega
  show BraidDisk.mulBraid _ _ = BraidDisk.mulBraid _ _
  rw [BraidDisk.mulBraid_mk, BraidDisk.mulBraid_mk]
  exact Quotient.sound (far_isotopic n i j hij)
