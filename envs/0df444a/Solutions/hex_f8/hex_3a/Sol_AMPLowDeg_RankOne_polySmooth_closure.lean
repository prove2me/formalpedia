-- Prove2me | solution 1 for AMPLowDeg.RankOne.polySmooth_closure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:12:49.295147+00:00
-- url     : https://prove2.me/submissions/9d15fefa-36f2-4fba-b7fd-a5842eeb6a74

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_FC
open AMPLowDeg.RankOne

/-- polynomial-bound predicate -/
def PB (g : ℝ → ℝ) : Prop := ∃ C : ℝ, ∃ L : ℕ, ∀ x : ℝ, |g x| ≤ C * (1 + |x|) ^ L

lemma PB.nonneg {g : ℝ → ℝ} (h : PB g) : ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ x, |g x| ≤ C * (1 + |x|) ^ L := by
  obtain ⟨C, L, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, L, fun x => (hC x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma pow_mono_one (x : ℝ) {L M : ℕ} (h : L ≤ M) : (1 + |x|) ^ L ≤ (1 + |x|) ^ M :=
  pow_le_pow_right₀ (by linarith [abs_nonneg x]) h

lemma PB.add {f g : ℝ → ℝ} (hf : PB f) (hg : PB g) : PB (fun x => f x + g x) := by
  obtain ⟨C1, h1, L1, hC1⟩ := hf.nonneg
  obtain ⟨C2, h2, L2, hC2⟩ := hg.nonneg
  refine ⟨C1 + C2, L1 + L2, fun x => ?_⟩
  have a := hC1 x; have b := hC2 x
  have e1 := pow_mono_one x (Nat.le_add_right L1 L2)
  have e2 := pow_mono_one x (Nat.le_add_left L2 L1)
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C1 * (1 + |x|) ^ L1 + C2 * (1 + |x|) ^ L2 := add_le_add a b
    _ ≤ C1 * (1 + |x|) ^ (L1 + L2) + C2 * (1 + |x|) ^ (L1 + L2) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 h1) (mul_le_mul_of_nonneg_left e2 h2)
    _ = (C1 + C2) * (1 + |x|) ^ (L1 + L2) := by ring

lemma PB.mul {f g : ℝ → ℝ} (hf : PB f) (hg : PB g) : PB (fun x => f x * g x) := by
  obtain ⟨C1, h1, L1, hC1⟩ := hf.nonneg
  obtain ⟨C2, h2, L2, hC2⟩ := hg.nonneg
  refine ⟨C1 * C2, L1 + L2, fun x => ?_⟩
  rw [abs_mul, pow_add]
  calc |f x| * |g x| ≤ (C1 * (1 + |x|) ^ L1) * (C2 * (1 + |x|) ^ L2) :=
        mul_le_mul (hC1 x) (hC2 x) (abs_nonneg _) (by positivity)
    _ = C1 * C2 * ((1 + |x|) ^ L1 * (1 + |x|) ^ L2) := by ring

lemma PB.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : PB f) : PB (fun x => c * f x) :=
  PB.mul ⟨|c|, 0, fun x => by simp⟩ hf

lemma PB.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, PB (f i)) :
    PB (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun x => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact PB.add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma PB.finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, PB (f i)) :
    PB (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, fun x => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact PB.mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma PB.congr {f g : ℝ → ℝ} (hf : PB f) (h : ∀ x, |g x| ≤ |f x|) : PB g := by
  obtain ⟨C, L, hC⟩ := hf; exact ⟨C, L, fun x => (h x).trans (hC x)⟩

lemma polySmooth_iff (f : ℝ → ℝ) : PolySmooth f ↔
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ ∀ j, PB (iteratedDeriv j f) := Iff.rfl

lemma ps_deriv {f : ℝ → ℝ} (hf : PolySmooth f) : PolySmooth (deriv f) := by
  refine ⟨?_, fun j => ?_⟩
  · exact (contDiff_infty_iff_deriv.mp hf.1).2
  · have := hf.2 (j + 1); rwa [iteratedDeriv_succ'] at this

lemma ps_iteratedDeriv {f : ℝ → ℝ} (j : ℕ) (hf : PolySmooth f) : PolySmooth (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ps_deriv ih

lemma ps_const (c : ℝ) : PolySmooth (fun _ => c) := by
  refine ⟨contDiff_const, fun j => ⟨|c|, 0, fun x => ?_⟩⟩
  rw [iteratedDeriv_const]; split_ifs <;> simp

lemma ps_id : PolySmooth (fun x => x) := by
  refine ⟨contDiff_id, fun j => ?_⟩
  rcases j with _ | _ | j
  · exact ⟨1, 1, fun x => by simp⟩
  · exact ⟨1, 0, fun x => by simp⟩
  · refine ⟨0, 0, fun x => ?_⟩
    have : iteratedDeriv (j + 2) (fun x : ℝ => x) = fun _ => 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have h1 : deriv (fun x : ℝ => x) = fun _ => 1 := by funext; simp
      rw [h1]; have h2 : deriv (fun _ : ℝ => (1:ℝ)) = fun _ => 0 := by funext; simp
      rw [h2]; funext y; rw [iteratedDeriv_const]; simp
    simp [this]

lemma ps_mul {f g : ℝ → ℝ} (hf : PolySmooth f) (hg : PolySmooth g) :
    PolySmooth (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun j => ?_⟩
  have hb : PB (fun x => ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (j - i) g x|) := by
    apply PB.finset_sum; intro i _
    exact PB.mul (PB.const_mul _ (PB.congr (hf.2 i) fun x => by simp)) (PB.congr (hg.2 (j - i)) fun x => by simp)
  refine hb.congr fun x => ?_
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hf.1 hg.1 x (n := j)
    (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  refine h.trans (le_trans (le_refl _) (le_abs_self _))

lemma ps_add {f g : ℝ → ℝ} (hf : PolySmooth f) (hg : PolySmooth g) :
    PolySmooth (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun j => ?_⟩
  have : iteratedDeriv j (fun x => f x + g x) = fun x => iteratedDeriv j f x + iteratedDeriv j g x := by
    funext x
    exact iteratedDeriv_add (hf.1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.1.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [this]; exact PB.add (hf.2 j) (hg.2 j)

end AMPLD_FC

open AMPLowDeg.RankOne

theorem solution :
    (∀ c : ℝ, PolySmooth (fun _ => c)) ∧ PolySmooth (fun x => x) ∧
    (∀ f g : ℝ → ℝ, PolySmooth f → PolySmooth g → PolySmooth (fun x => f x * g x)) ∧
    (∀ f g : ℝ → ℝ, PolySmooth f → PolySmooth g → PolySmooth (fun x => f x + g x)) ∧
    (∀ f : ℝ → ℝ, PolySmooth f → PolySmooth (deriv f)) ∧
    (∀ (f : ℝ → ℝ) (j : ℕ), PolySmooth f → PolySmooth (iteratedDeriv j f)) :=
  ⟨AMPLD_FC.ps_const, AMPLD_FC.ps_id, fun _ _ => AMPLD_FC.ps_mul, fun _ _ => AMPLD_FC.ps_add,
    fun _ => AMPLD_FC.ps_deriv, fun _ j => AMPLD_FC.ps_iteratedDeriv j⟩
