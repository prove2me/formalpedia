-- Prove2me | solution 1 for FourBlockIP350.Main.coarse_jensen
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:00:50.244091+00:00
-- url     : https://prove2.me/submissions/c0960536-aa7a-495d-905f-0694860a3ffe

import Mathlib
import Definitions.hex_0c.hex_04.Def_FourBlockIP350_Main_LatticeConvexity
import Theorems.hex_84.hex_f1.Thm_FourBlockIP350_Main_simplex_jensen

namespace FourBlockIP350.Main.LAT2CJ

open FourBlockIP350.Main
open scoped BigOperators

theorem realVec_smul {k : ℕ} (c : ℤ) (x : ZVec k) :
    realVec (c • x) = (c : ℝ) • realVec x := by
  funext j; simp [realVec]

/-- `r+1` affinely independent points in `ℝ^k` force `r ≤ k`. -/
theorem indep_le {k r : ℕ} (p : Fin (r+1) → ZVec k) (hp : IndependentPoints p) : r ≤ k := by
  let v : Fin r → RVec k := fun i => realVec (p i.succ) - realVec (p 0)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let lam : Fin (r+1) → ℝ := Fin.cons (-(∑ j, g j)) g
    have h1 : ∑ j, lam j = 0 := by
      simp [lam, Fin.sum_univ_succ]
    have h2 : (∑ j, lam j • realVec (p j)) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [lam, Fin.cons_zero, Fin.cons_succ]
      have : (∑ j, g j • v j) = ∑ j, g j • realVec (p j.succ) - (∑ j, g j) • realVec (p 0) := by
        simp [v, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [this] at hg
      rw [neg_smul]
      linear_combination (norm := skip) hg
      abel_nf
    have := hp lam h1 h2 i.succ
    simpa [lam] using this
  have := hli.fintype_card_le_finrank
  simpa using this

/-- Jensen on an affinely independent family of coarse lattice points (from Claim 4.2.2). -/
theorem jensen_indep {k a : ℕ} (hk : 0 < k) (h : ZVec k → ℝ)
    (hh : MidpointConvex h) (p : Fin (a+1) → ZVec k)
    (hp : ∀ i, p i ∈ CoarseLattice k) (hind : IndependentPoints p) (lam : Fin (a+1) → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (z : ZVec k)
    (hrep : (∑ i, lam i • realVec (p i)) = realVec z) :
    h z ≤ ∑ i, lam i * h (p i) := by
  choose p' hp' using hp
  have hpk : ∀ i, p i = (k : ℤ) • p' i := fun i => (hp' i).symm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hind' : IndependentPoints p' := by
    intro μ h1 h2
    apply hind μ h1
    have : (∑ i, μ i • realVec (p i)) = (k : ℝ) • ∑ i, μ i • realVec (p' i) := by
      rw [Finset.smul_sum]; congr 1; funext i
      rw [hpk i, realVec_smul, smul_comm]; push_cast; rfl
    rw [this, h2, smul_zero]
  have har : a ≤ k := indep_le p' hind'
  have hmem : realVec z ∈ DilatedSimplex p' := by
    unfold DilatedSimplex
    rw [← hrep]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hlam i) hsum (fun i _ => ?_)
    apply subset_convexHull
    exact ⟨i, by show realVec _ = _; rw [hpk i]⟩
  have hJ := simplex_jensen hk har h hh p' hind' z hmem
  have hcoord : simplexCoordinates p' (realVec z) = lam := by
    have hA : AffineCoordinates p' (realVec z) lam := by
      refine ⟨hsum, ?_⟩
      rw [← hrep]; congr 1; funext i; rw [hpk i]
    have hex : ∃ l, AffineCoordinates p' (realVec z) l := ⟨lam, hA⟩
    unfold simplexCoordinates
    rw [dif_pos hex]
    have hc := Classical.choose_spec hex
    set l := Classical.choose hex
    funext i
    have := hind (fun j => l j - lam j) (by
        rw [Finset.sum_sub_distrib, hc.1, hsum]; ring) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        have e1 : (∑ j, l j • realVec (p j)) = realVec z := by
          rw [← hc.2]; congr 1; funext j; rw [hpk j]
        rw [e1, hrep, sub_self]) i
    linarith
  unfold simplexInterpolant at hJ
  rw [hcoord] at hJ
  convert hJ using 2 with i
  rw [hpk i]

theorem cj {k : ℕ} (hk : 0 < k) (h : ZVec k → ℝ)
    (hh : MidpointConvex h) (z : ZVec k) : ∀ (a : ℕ) (p : Fin (a+1) → ZVec k),
    (∀ i, p i ∈ CoarseLattice k) → ∀ (lam : Fin (a+1) → ℝ),
    (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
    (∑ i, lam i • realVec (p i)) = realVec z →
    h z ≤ ∑ i, lam i * h (p i) := by
  intro a
  induction a with
  | zero =>
    intro p hp lam hlam hsum hrep
    refine jensen_indep hk h hh p hp ?_ lam hlam hsum z hrep
    intro μ h1 _ i
    have : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst this
    simpa using h1
  | succ a ih =>
    intro p hp lam hlam hsum hrep
    by_cases hind : IndependentPoints p
    · exact jensen_indep hk h hh p hp hind lam hlam hsum z hrep
    · unfold IndependentPoints at hind
      push Not at hind
      obtain ⟨μ0, hμs, hμp, i0, hi0⟩ := hind
      -- choose sign so that the cost derivative is nonpositive
      obtain ⟨μ, hμs', hμp', hne, hc⟩ : ∃ μ : Fin (a+1+1) → ℝ, ∑ i, μ i = 0 ∧
          (∑ i, μ i • realVec (p i)) = 0 ∧ μ ≠ 0 ∧ ∑ i, μ i * h (p i) ≤ 0 := by
        have hne0 : μ0 ≠ 0 := fun e => hi0 (by rw [e]; rfl)
        by_cases hc0 : ∑ i, μ0 i * h (p i) ≤ 0
        · exact ⟨μ0, hμs, hμp, hne0, hc0⟩
        · refine ⟨-μ0, ?_, ?_, neg_ne_zero.mpr hne0, ?_⟩
          · simp [Finset.sum_neg_distrib, hμs]
          · simp [neg_smul, Finset.sum_neg_distrib, hμp]
          · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; linarith
      have hneg : ∃ i, μ i < 0 := by
        by_contra hcon
        push Not at hcon
        apply hne
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hcon j)).1 hμs' i (Finset.mem_univ _)
        simpa using this
      set S := Finset.univ.filter (fun i => μ i < 0) with hS
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hneg; exact ⟨i, by simp [hS, hi]⟩
      obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image (fun i => lam i / (-μ i)) hSne
      have hμj : μ j < 0 := by simpa [hS] using hjS
      set t := lam j / (-μ j) with ht
      have ht0 : 0 ≤ t := div_nonneg (hlam j) (by linarith)
      let lam' : Fin (a+1+1) → ℝ := fun i => lam i + t * μ i
      have hlam' : ∀ i, 0 ≤ lam' i := by
        intro i
        by_cases hi : μ i < 0
        · have hm := hjmin i (by simp [hS, hi])
          have hpos : 0 < -μ i := by linarith
          have : t * (-μ i) ≤ lam i := by
            calc t * -μ i ≤ lam i / -μ i * -μ i :=
                  mul_le_mul_of_nonneg_right hm hpos.le
              _ = lam i := div_mul_cancel₀ (lam i) (ne_of_gt hpos)
          simp only [lam']; nlinarith
        · push Not at hi; simp only [lam']; nlinarith [hlam i, mul_nonneg ht0 hi]
      have hlj : lam' j = 0 := by
        have hμj0 : μ j ≠ 0 := ne_of_lt hμj
        simp only [lam', ht]; field_simp; ring
      have hsum' : ∑ i, lam' i = 1 := by
        simp only [lam', Finset.sum_add_distrib, ← Finset.mul_sum, hμs', hsum]; ring
      have hrep' : (∑ i, lam' i • realVec (p i)) = realVec z := by
        simp only [lam', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hμp',
          smul_zero, add_zero, hrep]
      have hcost : ∑ i, lam' i * h (p i) ≤ ∑ i, lam i * h (p i) := by
        simp only [lam', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        nlinarith
      -- remove index j
      have e1 := Fin.sum_univ_succAbove (fun i => lam' i) j
      have e2 := Fin.sum_univ_succAbove (fun i => lam' i • realVec (p i)) j
      have e3 := Fin.sum_univ_succAbove (fun i => lam' i * h (p i)) j
      simp only [hlj, zero_add, zero_smul, zero_mul] at e1 e2 e3
      have := ih (fun i => p (j.succAbove i)) (fun i => hp _) (fun i => lam' (j.succAbove i))
        (fun i => hlam' _) (by rw [← e1]; exact hsum') (by rw [← e2]; exact hrep')
      rw [← e3] at this
      linarith

end FourBlockIP350.Main.LAT2CJ

open FourBlockIP350.Main in
theorem solution {k a : ℕ} (hk : 0 < k) (h : ZVec k → ℝ)
    (hh : MidpointConvex h) (p : Fin (a+1) → ZVec k)
    (hp : ∀ i, p i ∈ CoarseLattice k) (lam : Fin (a+1) → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (z : ZVec k) (hz : z ∈ CoarseLattice k)
    (hrep : (∑ i, lam i • realVec (p i)) = realVec z) :
    h z ≤ ∑ i, lam i * h (p i) :=
  FourBlockIP350.Main.LAT2CJ.cj hk h hh z a p hp lam hlam hsum hrep
