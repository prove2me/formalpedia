-- Prove2me | solution 1 for AverageSensitivity.polynomial_bound_sqrt_two_pi_three_half_general
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-12T14:11:55.463895+00:00
-- url     : https://prove2.me/submissions/59adcbb5-fc5e-4b41-b9d0-4ab5833a3525

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_5c.hex_cc.Def_AvgSensBundleCore
open OAI.LeanBlast.GotsmanLinial
set_option autoImplicit false

namespace AverageSensitivity

open OAI.LeanBlast.GotsmanLinial

variable {n : ℕ} {P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ}

theorem edge_recovery_three_half (hP : OrthogonalProjectionFamily P)
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (htotal : hsNormSq (centeredGrading P) = (n : ℝ) * (2 : ℝ) ^ n / 4)
    (h : Cube n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    ((orderedConstantEdges h).card : ℝ) ≤
      (3 / 2) * hsNormSq (centeredGrading P * signMatrix h + signMatrix h * centeredGrading P) := by
  classical
  set M := centeredGrading P with hMdef
  -- Shorthands as plain local definitions via `let` are avoided; we write sums explicitly.
  have hMs : M.conjTranspose = M := centeredGrading_conjTranspose hP
  have hwsym : ∀ x y : Cube n, ‖M y x‖ ^ 2 = ‖M x y‖ ^ 2 := by
    intro x y
    have hxy := congrArg (fun X : Matrix (Cube n) (Cube n) ℂ => X y x) hMs
    simp only [Matrix.conjTranspose_apply] at hxy
    rw [← hxy]
    simp [Complex.norm_conj]
  -- Step E4: T = 4*(A0+Ah+Fh), proved below as hT4.
  have hT4 : hsNormSq (M * signMatrix h + signMatrix h * M) =
      4 * ((∑ x : Cube n, ‖M x x‖ ^ 2) +
        (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ‖M x (flip i x)‖ ^ 2) +
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0))) := by
    have hentry : ∀ x y : Cube n,
        ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 =
          (h x + h y) ^ 2 * ‖M x y‖ ^ 2 := by
      intro x y
      simp only [signMatrix, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply]
      have heq : M x y * (h y : ℂ) + (h x : ℂ) * M x y = (((h x + h y : ℝ) : ℂ)) * M x y := by
        push_cast
        ring
      rw [heq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsignsq : ∀ x y : Cube n, (h x + h y) ^ 2 =
        (if h x = h y then (4 : ℝ) else 0) := by
      intro x y
      rcases hh x with hx | hx <;> rcases hh y with hy | hy <;> norm_num [hx, hy]
    have hsplit : hsNormSq (M * signMatrix h + signMatrix h * M) =
        (∑ x : Cube n, ∑ y : Cube n,
          (if hammingDist x y = 0 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) +
        (∑ x : Cube n, ∑ y : Cube n,
          (if hammingDist x y = 1 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) +
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) := by
      simp only [hsNormSq]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h0 : hammingDist x y = 0
      · rw [if_pos h0, if_neg (by omega : ¬ hammingDist x y = 1),
          if_neg (by omega : ¬ 2 ≤ hammingDist x y)]
        simp
      · by_cases h1 : hammingDist x y = 1
        · rw [if_neg h0, if_pos h1, if_neg (by omega : ¬ 2 ≤ hammingDist x y)]
          simp
        · have h2 : 2 ≤ hammingDist x y := by omega
          rw [if_neg h0, if_neg h1, if_pos h2]
          simp
    rw [hsplit]
    have hpart0 : (∑ x : Cube n, ∑ y : Cube n,
        (if hammingDist x y = 0 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) =
        4 * (∑ x : Cube n, ‖M x x‖ ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · rw [hammingDist_self, if_pos rfl, hentry, hsignsq]
        simp
      · intro b _ hb
        rw [if_neg]
        intro hdist
        exact hb (hammingDist_eq_zero.mp hdist).symm
      · simp
    have hpart1 : (∑ x : Cube n, ∑ y : Cube n,
        (if hammingDist x y = 1 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) =
        4 * (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ‖M x (flip i x)‖ ^ 2) := by
      rw [Finset.mul_sum]
      have hswap1 : (∑ x : Cube n, ∑ y : Cube n,
          (if hammingDist x y = 1 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) =
          ∑ x : Cube n, ∑ i : Fin n, ‖(M * signMatrix h + signMatrix h * M) x (flip i x)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        exact sum_dist_one_eq_sum_flip x _
      rw [hswap1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      rw [hentry, hsignsq]
      by_cases heq : h x = h (flip i x)
      · rw [if_pos heq, if_pos heq]
      · rw [if_neg heq, if_neg heq]
        simp
    have hpart2 : (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) =
        4 * (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h2 : 2 ≤ hammingDist x y
      · by_cases heq : h x = h y
        · rw [if_pos h2, if_pos ⟨h2, heq⟩, hentry, hsignsq, if_pos heq]
        · rw [if_pos h2, if_neg (fun hc => heq hc.2), hentry, hsignsq, if_neg heq]
          simp
      · rw [if_neg h2, if_neg (fun hc => h2 hc.1)]
        simp
    rw [hpart0, hpart1, hpart2]
    ring
  -- Step E1: the ordered-constant-edge count as a sum of ones over equal slots.
  have hE1 : ((orderedConstantEdges h).card : ℝ) =
      ∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)), (1 : ℝ) := by
    rw [card_orderedConstantEdges]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_eq_sum_ones]
    simp only [Nat.cast_sum, Nat.cast_one]
  -- Identity (3) with the grading folded to `M`.
  have hdiag := diagonal_mass_identity hP htri htotal
  rw [← hMdef] at hdiag
  -- Step E2: sum the diagonal identity over equal slots.
  have hslots : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
        (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
          4 * ‖M x y‖ ^ 2))) =
      ((orderedConstantEdges h).card : ℝ) -
        ∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ∑ y : Cube n, ‖gradeDiag P (coordinateSignMatrix i) x y‖ ^ 2 := by
    have step1 : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
            4 * ‖M x y‖ ^ 2))) =
        ∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          (1 - ∑ y : Cube n, ‖gradeDiag P (coordinateSignMatrix i) x y‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      have hd := diag_identity hP i (htri i) x
      rw [← hMdef] at hd
      exact hd
    rw [step1, hE1]
    simp_rw [Finset.sum_sub_distrib]
  -- The slot-restricted grade-diagonal mass is at most the total grade-diagonal mass.
  have hslotA_le : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
        ∑ y : Cube n, ‖gradeDiag P (coordinateSignMatrix i) x y‖ ^ 2) ≤
      ∑ i : Fin n, hsNormSq (gradeDiag P (coordinateSignMatrix i)) := by
    apply Finset.sum_le_sum
    intro i _
    simp only [hsNormSq]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro x _ _
    exact Finset.sum_nonneg fun y _ => by positivity
  have hSnn : 0 ≤ ∑ i : Fin n, hsNormSq (gradeDiag P (coordinateSignMatrix i)) :=
    Finset.sum_nonneg fun i _ => hsNormSq_nonneg _
  have hAh : 0 ≤ ∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
      ‖M x (flip i x)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => by positivity
  have hFh : 0 ≤ ∑ x : Cube n, ∑ y : Cube n,
      (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  -- Step E3: the slot sum decomposes into the distance-1 term plus the ν' mass.
  have hpair2 : ∀ x y : Cube n,
      (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then ‖M x y‖ ^ 2 else (0 : ℝ))) =
        (if hammingDist x y = 1 then (if h x = h y then ‖M x y‖ ^ 2 else 0) else 0) +
        (if 2 ≤ hammingDist x y then
          (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) * ‖M x y‖ ^ 2
         else 0) := by
    intro x y
    by_cases h1 : hammingDist x y = 1
    · rw [if_pos h1, if_neg (by omega : ¬ 2 ≤ hammingDist x y), add_zero]
      have hcard : (Finset.univ.filter fun i => x i ≠ y i).card = 1 := h1
      rw [Finset.card_eq_one] at hcard
      obtain ⟨i, hi⟩ := hcard
      have hxi : x i ≠ y i := by
        have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by rw [hi]; simp
        exact (Finset.mem_filter.mp hmem).2
      have honly : ∀ k : Fin n, x k ≠ y k → k = i := by
        intro k hk
        by_contra hki
        have hmem : k ∈ Finset.univ.filter (fun i => x i ≠ y i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [hi] at hmem
        exact hki (Finset.mem_singleton.mp hmem)
      have hflipy : flip i x = y := by
        funext k
        by_cases hk : k = i
        · subst k
          rw [flip_apply_same]
          cases hxi' : x i <;> cases hyi' : y i <;> simp [hxi', hyi'] at hxi ⊢
        · rw [flip_apply_ne i x k hk]
          have hc : ¬ (x k ≠ y k) := fun hc => hk (honly k hc)
          exact not_not.mp hc
      calc (∑ k : Fin n, (if h x = h (flip k x) ∧ x k ≠ y k then ‖M x y‖ ^ 2 else (0 : ℝ)))
          = ∑ k ∈ ({i} : Finset (Fin n)),
              (if h x = h (flip k x) ∧ x k ≠ y k then ‖M x y‖ ^ 2 else (0 : ℝ)) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro k _ hk
            rw [Finset.mem_singleton] at hk
            rw [if_neg]
            rintro ⟨-, hkd⟩
            exact hk (honly k hkd)
        _ = (if h x = h (flip i x) ∧ x i ≠ y i then ‖M x y‖ ^ 2 else (0 : ℝ)) := by
            rw [Finset.sum_singleton]
        _ = (if h x = h y then ‖M x y‖ ^ 2 else 0) := by
            rw [hflipy]
            by_cases heq : h x = h y
            · rw [if_pos heq, if_pos ⟨heq, hxi⟩]
            · rw [if_neg heq, if_neg (fun hc => heq hc.1)]
    · rw [if_neg h1]
      by_cases h2 : 2 ≤ hammingDist x y
      · rw [if_pos h2]
        have hfactor : (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then ‖M x y‖ ^ 2 else (0 : ℝ))) =
            (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) * ‖M x y‖ ^ 2 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hc : h x = h (flip i x) ∧ x i ≠ y i
          · rw [if_pos hc, if_pos hc]; ring
          · rw [if_neg hc, if_neg hc]; ring
        rw [hfactor]
        ring
      · have h0 : hammingDist x y = 0 := by omega
        have hxy : x = y := hammingDist_eq_zero.mp h0
        subst y
        rw [if_neg h2, add_zero]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        rintro ⟨-, hdi⟩
        exact hdi (by simp)
  -- Helper: at distance 1, a differing coordinate determines the flip.
  have hdiff1 : ∀ (x y : Cube n) (i : Fin n), hammingDist x y = 1 → x i ≠ y i →
      flip i x = y := by
    intro x y i h1 hxi
    funext k
    by_cases hk : k = i
    · subst k
      rw [flip_apply_same]
      cases hxi' : x i <;> cases hyi' : y i <;> simp [hxi', hyi'] at hxi ⊢
    · rw [flip_apply_ne i x k hk]
      have hcard : (Finset.univ.filter fun i => x i ≠ y i).card = 1 := h1
      rw [Finset.card_eq_one] at hcard
      obtain ⟨j, hj⟩ := hcard
      have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ y i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      rw [hj] at hmem
      have hij : i = j := Finset.mem_singleton.mp hmem
      have hnot : k ∉ Finset.univ.filter (fun i => x i ≠ y i) := by
        rw [hj]
        simp only [Finset.mem_singleton]
        exact fun hkj => hk (by rw [hkj, hij])
      have hc : ¬ (x k ≠ y k) :=
        fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hc⟩)
      exact not_not.mp hc
  -- Inner coordinate sum with the flip excluded (used in E3b).
  have hinner : ∀ x y : Cube n,
      (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else (0 : ℝ))) =
        (if 2 ≤ hammingDist x y then
          (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) * ‖M x y‖ ^ 2
         else 0) := by
    intro x y
    by_cases h2 : 2 ≤ hammingDist x y
    · rw [if_pos h2]
      have hne1 : hammingDist x y ≠ 1 := by omega
      have hpoint : ∀ i : Fin n,
          (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else (0 : ℝ)) =
          (if h x = h (flip i x) ∧ x i ≠ y i then ‖M x y‖ ^ 2 else (0 : ℝ)) := by
        intro i
        have hne : y ≠ flip i x := by
          intro heq
          have hd : hammingDist x y = 1 := by
            rw [heq]
            exact hammingDist_flip i x
          omega
        by_cases hc : h x = h (flip i x) ∧ x i ≠ y i
        · rw [if_pos ⟨hc.1, hc.2, hne⟩, if_pos hc]
        · rw [if_neg (fun hc' => hc ⟨hc'.1, hc'.2.1⟩), if_neg hc]
      rw [Finset.sum_congr rfl (fun i _ => hpoint i)]
      have hp := hpair2 x y
      rw [if_neg hne1, if_pos h2, zero_add] at hp
      exact hp
    · rw [if_neg h2]
      by_cases h1 : hammingDist x y = 1
      · apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        rintro ⟨-, hdi, hne⟩
        exact hne (hdiff1 x y i h1 hdi).symm
      · have h0 : hammingDist x y = 0 := by omega
        have hxy : x = y := hammingDist_eq_zero.mp h0
        subst y
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        rintro ⟨-, hdi, -⟩
        exact hdi (by simp)
  -- Step E3b: the slot sum equals 4·(A_h + ν'-mass at distance ≥ 2).
  have hE3b : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
        (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
          4 * ‖M x y‖ ^ 2))) =
      4 * ((∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ‖M x (flip i x)‖ ^ 2) +
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then
            (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) *
              ‖M x y‖ ^ 2 else 0))) := by
    have hpoint : ∀ (i : Fin n) (x : Cube n) (hy : h x = h (flip i x)) (y : Cube n),
        (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else 4 * ‖M x y‖ ^ 2) =
          (if y = flip i x ∧ h x = h (flip i x) then (4 : ℝ) * ‖M x (flip i x)‖ ^ 2 else 0) +
          (4 * (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)) := by
      intro i x hy y
      by_cases hdy : y = flip i x
      · subst y
        have hcc : cubeCoord x i ≠ cubeCoord (flip i x) i := by
          have h1 : cubeCoord (flip i x) i = -cubeCoord x i := cubeCoord_flip_same x i
          rcases cubeCoord_cases x i with hc | hc <;> rw [h1, hc] <;> norm_num
        rw [if_neg hcc, if_pos ⟨rfl, hy⟩, if_neg (fun hc => hc.2.2 rfl)]
        ring
      · have hcciff : cubeCoord x i = cubeCoord y i ↔ x i = y i := cubeCoord_eq_iff x y i
        have hnotind : ¬ (y = flip i x ∧ h x = h (flip i x)) := fun hc => hdy hc.1
        rw [if_neg hnotind]
        by_cases hxy : x i = y i
        · have hnottri : ¬ (h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x) :=
            fun hc => hc.2.1 hxy
          rw [if_pos (hcciff.mpr hxy), if_neg hnottri]
          ring
        · have hnotccc : ¬ cubeCoord x i = cubeCoord y i := fun hc => hxy (hcciff.mp hc)
          rw [if_neg hnotccc, if_pos ⟨hy, hxy, hdy⟩]
          ring
    have hsumY : ∀ (i : Fin n) (x : Cube n) (hx : x ∈ Finset.univ.filter (fun x => h x = h (flip i x))),
        (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else 4 * ‖M x y‖ ^ 2)) =
          4 * ‖M x (flip i x)‖ ^ 2 +
          4 * (∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)) := by
      intro i x hx
      have hy : h x = h (flip i x) := (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl (fun y _ => hpoint i x hy y), Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (flip i x)]
        · rw [if_pos ⟨rfl, hy⟩]
        · intro b _ hb
          rw [if_neg (fun hc => hb hc.1)]
        · simp
      · rw [Finset.mul_sum]
    -- Assemble over slots.
    have stepA : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else 4 * ‖M x y‖ ^ 2))) =
        4 * ((∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            ‖M x (flip i x)‖ ^ 2) +
          (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            ∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0))) := by
      have h1 : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            (4 * ‖M x (flip i x)‖ ^ 2 +
              4 * (∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)))) =
          (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else 4 * ‖M x y‖ ^ 2))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro x hx
        exact (hsumY i x hx).symm
      rw [← h1]
      simp_rw [Finset.sum_add_distrib]
      rw [mul_add]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    -- Swap the triple sum into (x, y, i) order and apply `hinner`.
    have stepB : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)) =
        ∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then
            (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) *
              ‖M x y‖ ^ 2 else 0) := by
      have hfil : ∀ i : Fin n, (∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            ∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)) =
          ∑ x : Cube n, ∑ y : Cube n,
            (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0) := by
        intro i
        symm
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hslot : h x = h (flip i x)
        · rw [if_pos hslot]
        · rw [if_neg hslot]
          apply Finset.sum_eq_zero
          intro y _
          exact if_neg (fun hc => hslot hc.1)
      rw [Finset.sum_congr rfl (fun i _ => hfil i)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      exact hinner x y
    rw [stepA, stepB]
  -- Step E6a: pointwise bound for the symmetrized excess coefficient.
  have hpointbound : ∀ x y : Cube n,
      (if 2 ≤ hammingDist x y then
        ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
          (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
          (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else (0 : ℝ)) ≤
      (if 3 ≤ hammingDist x y then (2 : ℝ) * ‖M x y‖ ^ 2 else 0) := by
    intro x y
    by_cases h3 : 3 ≤ hammingDist x y
    · rw [if_pos h3, if_pos (by omega : 2 ≤ hammingDist x y)]
      have hnn1 : 0 ≤ ∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      have hnn2 : 0 ≤ ∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
      have hcoef : ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
            (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
            (if h x = h y then (2 : ℝ) else 0)) ≤ 2 := by
        by_cases heq : h x = h y
        · rw [if_pos heq]; linarith
        · rw [if_neg heq]; linarith
      have := mul_le_mul_of_nonneg_right hcoef hw
      linarith
    · rw [if_neg h3]
      by_cases h2 : 2 ≤ hammingDist x y
      · rw [if_pos h2]
        have hd2 : hammingDist x y = 2 := by omega
        by_cases heq : h x = h y
        · rw [if_pos heq]
          have hnn1 : 0 ≤ ∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          have hnn2 : 0 ≤ ∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
          have : ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
              (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) - 2) *
              ‖M x y‖ ^ 2 ≤ 0 := by
            apply mul_nonpos_of_nonpos_of_nonneg _ hw
            linarith
          linarith
        · rw [if_neg heq]
          have hcard : (Finset.univ.filter fun i => x i ≠ y i).card = 2 := hd2
          rw [Finset.card_eq_two] at hcard
          obtain ⟨i, j, hij, hset⟩ := hcard
          have hxi : x i ≠ y i := by
            have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
              rw [hset]; simp
            exact (Finset.mem_filter.mp hmem).2
          have hxj : x j ≠ y j := by
            have hmem : j ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
              rw [hset]; simp
            exact (Finset.mem_filter.mp hmem).2
          have hxy : ∀ k : Fin n, x k ≠ y k → k = i ∨ k = j := by
            intro k hk
            have hmem : k ∈ Finset.univ.filter (fun i => x i ≠ y i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
            rw [hset] at hmem
            simpa using hmem
          have hsq := square_argument hij hxi hxj hxy heq
          have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
          have hcoef : ((2 : ℝ) - ((∑ k : Fin n, (if x k ≠ y k ∧ h (flip k x) ≠ h x then (1 : ℝ) else 0)) +
              (∑ k : Fin n, (if x k ≠ y k ∧ h (flip k y) ≠ h y then (1 : ℝ) else 0))) - 0) ≤ 0 := by
            linarith
          have := mul_nonpos_of_nonpos_of_nonneg hcoef hw
          linarith
      · rw [if_neg h2]
  -- Step E6b: symmetrization identity for the excess `R`.
  have hRdef : (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) -
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0)) =
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
            (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
            (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0)) / 2 := by
    have hswap : (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) =
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [hammingDist_comm y x, hwsym]
      congr 3
      apply Finset.sum_congr rfl
      intro i _
      by_cases hc : x i ≠ y i ∧ h (flip i x) ≠ h x
      · rw [if_pos hc, if_pos ⟨fun hne => hc.1 (by exact hne.symm), hc.2⟩]
      · rw [if_neg hc, if_neg (fun hc' => hc ⟨fun hne => hc'.1 (by exact hne.symm), hc'.2⟩)]
    have hpoint2 : ∀ x y : Cube n,
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0) +
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)
        = (if 2 ≤ hammingDist x y then ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
            (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
            (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0) +
          2 * (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0) := by
      intro x y
      by_cases h2 : 2 ≤ hammingDist x y
      · rw [if_pos h2, if_pos h2, if_pos h2]
        by_cases heq : h x = h y
        · rw [if_pos heq, if_pos ⟨h2, heq⟩]
          ring
        · rw [if_neg heq, if_neg (fun hc => heq hc.2)]
          ring
      · have hnotconj : ¬ (2 ≤ hammingDist x y ∧ h x = h y) := fun hc => h2 hc.1
        rw [if_neg h2, if_neg h2, if_neg h2, if_neg hnotconj]
        ring
    have hsum2 : (∑ x : Cube n, ∑ y : Cube n,
          ((if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0) +
           (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0))) =
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
              (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
              (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0)) +
        2 * (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0)) := by
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hpoint2 x y))]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    -- The ν-side sum plus its swap equals twice itself; split the merged sum.
    have hsplit2 : (∑ x : Cube n, ∑ y : Cube n,
          ((if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0) +
           (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0))) =
        2 * (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hswap]
      ring
    linarith [hsum2, hsplit2]
  -- Step E6c: pointwise bound summed — the excess R is at most the ρ≥3 mass.
  have hRbound : (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) -
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0)) ≤
      ∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then ‖M x y‖ ^ 2 else 0) := by
    rw [hRdef]
    have hle : (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
              (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
              (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0)) ≤
        ∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then (2 : ℝ) * ‖M x y‖ ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      exact hpointbound x y
    have hscale : (∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then (2 : ℝ) * ‖M x y‖ ^ 2 else 0)) =
        2 * (∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then ‖M x y‖ ^ 2 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h3 : 3 ≤ hammingDist x y
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3]
        ring
    linarith
  -- Step E6d: the ρ≥3 mass is at most half the (ρ−1) excess, hence at most A₀/2.
  have hrho3 : (∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then ‖M x y‖ ^ 2 else 0)) ≤
      (1 / 2) * (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ((hammingDist x y : ℝ) - 1) * ‖M x y‖ ^ 2 else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    by_cases h3 : 3 ≤ hammingDist x y
    · have h2 : 2 ≤ hammingDist x y := by omega
      rw [if_pos h3, if_pos h2]
      have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
      have hρ : (3 : ℝ) ≤ (hammingDist x y : ℝ) := by exact_mod_cast h3
      have hcoef : (1 : ℝ) ≤ (1 / 2) * ((hammingDist x y : ℝ) - 1) := by linarith
      calc ‖M x y‖ ^ 2 = 1 * ‖M x y‖ ^ 2 := by ring
        _ ≤ ((1 / 2) * ((hammingDist x y : ℝ) - 1)) * ‖M x y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef hw
        _ = (1 / 2) * (((hammingDist x y : ℝ) - 1) * ‖M x y‖ ^ 2) := by ring
    · rw [if_neg h3]
      by_cases h2 : 2 ≤ hammingDist x y
      · rw [if_pos h2]
        have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
        have hρ : (2 : ℝ) ≤ (hammingDist x y : ℝ) := by exact_mod_cast h2
        have hcoef : (0 : ℝ) ≤ (1 / 2) * (((hammingDist x y : ℝ) - 1) * ‖M x y‖ ^ 2) := by
          apply mul_nonneg (by norm_num)
          exact mul_nonneg (by linarith) hw
        linarith
      · rw [if_neg h2]
        norm_num
  -- Step E6e: ν' mass at distance ≥2 splits as excess plus (1−ν) mass.
  have hNp : (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then
          (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0)) =
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ((hammingDist x y : ℝ) - 1) * ‖M x y‖ ^ 2 else 0)) +
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h2 : 2 ≤ hammingDist x y
    · rw [if_pos h2, if_pos h2, if_pos h2]
      have hν := nu_add_nuprime h x y
      have hν'eq : (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) =
          (hammingDist x y : ℝ) - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) := by
        have hνtrim : (∑ i : Fin n, (if x i ≠ y i ∧ h x = h (flip i x) then (1 : ℝ) else 0)) =
            (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hc : x i ≠ y i ∧ h x = h (flip i x)
          · rw [if_pos hc, if_pos ⟨hc.2, hc.1⟩]
          · rw [if_neg hc, if_neg (fun hc' => hc ⟨hc'.2, hc'.1⟩)]
        rw [← hνtrim]
        linarith
      rw [hν'eq]
      ring
    · rw [if_neg h2, if_neg h2, if_neg h2]
      ring
  -- Nonnegativity of the diagonal mass (for the final linarith).
  have hA0nn : 0 ≤ ∑ x : Cube n, ‖M x x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => by positivity
  -- Final assembly.
  have hgoal : ((orderedConstantEdges h).card : ℝ) ≤
      (3 / 2) * hsNormSq (M * signMatrix h + signMatrix h * M) := by
    linarith [hslots, hE3b, hdiag, hNp, hRbound, hrho3, hslotA_le, hT4, hAh, hFh, hSnn, hA0nn]
  exact hgoal

theorem sensitivity_finite_range_of_grading_three_half {n d : ℕ} (hn : 1 ≤ n)
    (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ)
    (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ k, (Matrix.trace (P k)).re = (n.choose k.val : ℝ))
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (hvanish : ∀ r s : Fin (n + 1), r.val + s.val < n - d →
      P s * signMatrix (fun x => fullParity x * f x) * P r = 0) :
    averageSensitivity f ≤
      6*(d:ℝ)*mad n*((n:ℝ)+(d:ℝ))/((n:ℝ)+2*(d:ℝ)) := by
  classical
  let h : Cube n → ℝ := fun x => fullParity x * f x
  let H : Matrix (Cube n) (Cube n) ℂ := signMatrix h
  let M : Matrix (Cube n) (Cube n) ℂ := centeredGrading P
  have hh (x : Cube n) : h x = 1 ∨ h x = -1 := parity_twist_cases hf x
  have htotal : hsNormSq M = (n : ℝ) * (2 : ℝ) ^ n / 4 := by
    change hsNormSq (centeredGrading P) = _
    rw [hsNormSq_centeredGrading_trace hP]
    simp_rw [htrace]
    simpa only [mul_comm] using sum_choose_centered_sq n
  have hedge : ((orderedConstantEdges h).card : ℝ) ≤
      (3 / 2) * hsNormSq (M * H + H * M) := edge_recovery_three_half hP htri htotal h hh
  have henergy : hsNormSq (M * H + H * M) ≤
      (4*(d:ℝ)*mad n*((n:ℝ)+(d:ℝ))/((n:ℝ)+2*(d:ℝ)))*(2:ℝ)^n :=
    hsNormSq_centeredGrading_anticommutator_le_of_trace_finite_range n d hn P hP H
      (signMatrix_conjTranspose_mul h hh) (signMatrix_mul_conjTranspose h hh) htrace hvanish
  rw [averageSensitivity_eq_parity_edges hf]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) n)).mpr
  calc
    _ ≤ (3 / 2)*hsNormSq (M*H+H*M) := hedge
    _ ≤ (3 / 2)*((4*(d:ℝ)*mad n*((n:ℝ)+(d:ℝ))/((n:ℝ)+2*(d:ℝ)))*(2:ℝ)^n) :=
      mul_le_mul_of_nonneg_left henergy (by norm_num)
    _ = _ := by ring

theorem polynomial_refined_of_nonzero_finite_range_three_half {n d : ℕ} (hn : 1 ≤ n)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) (hd : p.totalDegree ≤ d)
    (hnz : ∀ x : Cube n, polynomialValue p x ≠ 0) :
    averageSensitivity (polynomialThreshold p) ≤
      6*(d:ℝ)*mad n*((n:ℝ)+(d:ℝ))/((n:ℝ)+2*(d:ℝ)) := by
  let w : Cube n → ℝ := fun x => |polynomialValue p x|
  have hw (x : Cube n) : 0 < w x := abs_pos.mpr (hnz x)
  apply sensitivity_finite_range_of_grading_three_half hn (polynomialThreshold p)
    (fun x => thresholdSign_cases (polynomialValue p x))
    (weightedProjectionMatrix w hw)
    (weightedProjectionMatrix_family w hw)
    (weightedProjectionMatrix_trace_re w hw)
  · intro i
    exact weightedProjectionMatrix_tridiagonal w hw i
  · intro r s hrs
    exact weightedProjectionMatrix_block_eq_zero_of_polynomial_degree p hp hd hnz r s hrs

/-- Finite-range bound with factor 6 for arbitrary multilinear `p`. -/

theorem polynomial_refined_finite_range_three_half {n d : ℕ} (hn : 1 ≤ n)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) (hd : p.totalDegree ≤ d) :
    averageSensitivity (polynomialThreshold p) ≤
      6*(d:ℝ)*mad n*((n:ℝ)+(d:ℝ))/((n:ℝ)+2*(d:ℝ)) := by
  obtain ⟨q,hq,hqd,hqnz,hqf⟩ := exists_nonzero_polynomial_same_threshold hp hd
  rw [←hqf]
  exact polynomial_refined_of_nonzero_finite_range_three_half hn q hq hqd hqnz

/-- The improved analytic bound: `AS(f) ≤ (6/√(2π))·d·√n`. -/

theorem polynomial_bound_sqrt_two_pi_three_half {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) (hdegree : p.totalDegree ≤ d) :
    averageSensitivity (polynomialThreshold p) ≤
      ((6:ℝ)/Real.sqrt (2*Real.pi))*(d:ℝ)*Real.sqrt (n:ℝ) := by
  have hfin := polynomial_refined_finite_range_three_half hn p hp hdegree
  have hdp : 0 < d := by omega
  have habs := mad_block_le_sqrt n d hdp
  have hsqrt_ne : Real.sqrt (2*Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 2*Real.pi)).ne'
  have hre : 6*(d:ℝ)*mad n*((n:ℝ)+(d:ℝ))/((n:ℝ)+2*(d:ℝ))
      = (6*(d:ℝ)) * (mad n * ((n:ℝ)+(d:ℝ))/((n:ℝ)+2*(d:ℝ))) := by
    rw [← mul_div_assoc, mul_assoc]
  calc
    averageSensitivity (polynomialThreshold p) ≤
        6*(d:ℝ)*mad n*((n:ℝ)+(d:ℝ))/((n:ℝ)+2*(d:ℝ)) := hfin
    _ = (6*(d:ℝ)) * (mad n * ((n:ℝ)+(d:ℝ))/((n:ℝ)+2*(d:ℝ))) := hre
    _ ≤ (6*(d:ℝ)) * (Real.sqrt (n:ℝ)/Real.sqrt (2*Real.pi)) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    _ = ((6:ℝ)/Real.sqrt (2*Real.pi))*(d:ℝ)*Real.sqrt (n:ℝ) := by
      field_simp [hsqrt_ne] <;> ring


end AverageSensitivity

open AverageSensitivity OAI.LeanBlast.GotsmanLinial in
theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (p : MvPolynomial (Fin n) ℝ) (hdegree : p.totalDegree ≤ d) :
    averageSensitivity (polynomialThreshold p) ≤
      ((6:ℝ)/Real.sqrt (2*Real.pi))*(d:ℝ)*Real.sqrt (n:ℝ) := by
  have hsame : polynomialThreshold (multilinearize p) = polynomialThreshold p := by
    funext x
    unfold polynomialThreshold
    rw [multilinearize_value]
  rw [←hsame]
  exact polynomial_bound_sqrt_two_pi_three_half hn hd _ (multilinearize_isMultilinear p)
    ((multilinearize_degree_le p).trans hdegree)

