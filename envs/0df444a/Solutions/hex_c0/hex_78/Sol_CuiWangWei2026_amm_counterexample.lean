-- Prove2me | solution 1 for CuiWangWei2026.amm_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T14:16:40.709827+00:00
-- url     : https://prove2.me/submissions/473a7d6e-5ad4-43f2-97fa-93ebcdbb9c69

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

/-!
Standalone proof of `CuiWangWei2026.amm_counterexample` (Theorem 1.3 of Akrami, Mackenzie,
Mayorov, Mehlhorn, Srinivas, Suzuki, Weidenbach, arXiv:2604.18216):
For every `n ≥ 3` and `m ≥ n + 5`, there exists a weighted-coverage valuation profile on
`n` agents and `m` goods with no complete EFX allocation.
-/

/-- Base 3-agent, 8-good monotone valuation (`0,1=A; 2,3=B; 4,5=C; 6=x; 7=y`). -/
private def val0 (i : Fin 3) (a1 a2 b1 b2 c1 c2 x y : Bool) : ℕ :=
  if !(a1 || a2 || b1 || b2 || c1 || c2 || x || y) then 0
  else
    let hasA := a1 || a2
    let hasB := b1 || b2
    let hasC := c1 || c2
    let (T, U, V) := match i with
      | ⟨0, _⟩ => (hasA, hasB, hasC)
      | ⟨1, _⟩ => (hasB, hasC, hasA)
      | ⟨2, _⟩ => (hasC, hasA, hasB)
    if U && V && x then 7
    else if T && y then 6
    else if U && V then 5
    else if T && x then 4
    else if (U || V) && y then 3
    else if T && (U || V) then 2
    else 1

private def val0S (i : Fin 3) (S : Finset (Fin 8)) : ℕ :=
  val0 i (decide ((0 : Fin 8) ∈ S)) (decide ((1 : Fin 8) ∈ S))
         (decide ((2 : Fin 8) ∈ S)) (decide ((3 : Fin 8) ∈ S))
         (decide ((4 : Fin 8) ∈ S)) (decide ((5 : Fin 8) ∈ S))
         (decide ((6 : Fin 8) ∈ S)) (decide ((7 : Fin 8) ∈ S))

private def val1S (i : Fin 3) (S : Finset (Fin 8)) : ℕ :=
  16 * val0S i S + S.card

private lemma val0_le_seven (i : Fin 3) (a1 a2 b1 b2 c1 c2 x y : Bool) :
    val0 i a1 a2 b1 b2 c1 c2 x y ≤ 7 := by
  fin_cases i <;> (unfold val0; dsimp; split_ifs <;> omega)

private lemma val0_core_mono (T1 U1 V1 x1 y1 T2 U2 V2 x2 y2 : Bool)
    (hT : T1 = true → T2 = true) (hU : U1 = true → U2 = true)
    (hV : V1 = true → V2 = true) (hx : x1 = true → x2 = true) (hy : y1 = true → y2 = true) :
    (if U1 && V1 && x1 then (7 : ℕ)
     else if T1 && y1 then 6
     else if U1 && V1 then 5
     else if T1 && x1 then 4
     else if (U1 || V1) && y1 then 3
     else if T1 && (U1 || V1) then 2
     else 1) ≤
    (if U2 && V2 && x2 then (7 : ℕ)
     else if T2 && y2 then 6
     else if U2 && V2 then 5
     else if T2 && x2 then 4
     else if (U2 || V2) && y2 then 3
     else if T2 && (U2 || V2) then 2
     else 1) := by
  cases T1 <;> cases U1 <;> cases V1 <;> cases x1 <;> cases y1 <;>
  cases T2 <;> cases U2 <;> cases V2 <;> cases x2 <;> cases y2 <;>
  simp_all

private lemma val0S_mono (i : Fin 3) {S T : Finset (Fin 8)} (hST : S ⊆ T) :
    val0S i S ≤ val0S i T := by
  unfold val0S val0
  have himp : ∀ g : Fin 8, decide (g ∈ S) = true → decide (g ∈ T) = true := by
    intro g hg; rw [decide_eq_true_eq] at hg ⊢; exact hST hg
  by_cases hS : S = ∅
  · subst hS; simp
  · have hT : T ≠ ∅ := fun h => hS (Finset.subset_empty.mp (h ▸ hST))
    have hS_ne : (decide ((0 : Fin 8) ∈ S) || decide ((1 : Fin 8) ∈ S) ||
        decide ((2 : Fin 8) ∈ S) || decide ((3 : Fin 8) ∈ S) ||
        decide ((4 : Fin 8) ∈ S) || decide ((5 : Fin 8) ∈ S) ||
        decide ((6 : Fin 8) ∈ S) || decide ((7 : Fin 8) ∈ S)) = true := by
      rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨g, hg⟩
      fin_cases g <;> (dsimp at hg; simp [hg])
    have hT_ne : (decide ((0 : Fin 8) ∈ T) || decide ((1 : Fin 8) ∈ T) ||
        decide ((2 : Fin 8) ∈ T) || decide ((3 : Fin 8) ∈ T) ||
        decide ((4 : Fin 8) ∈ T) || decide ((5 : Fin 8) ∈ T) ||
        decide ((6 : Fin 8) ∈ T) || decide ((7 : Fin 8) ∈ T)) = true := by
      rcases Finset.nonempty_iff_ne_empty.mpr hT with ⟨g, hg⟩
      fin_cases g <;> (dsimp at hg; simp [hg])
    simp only [hS_ne, hT_ne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hA : (decide ((0 : Fin 8) ∈ S) || decide ((1 : Fin 8) ∈ S)) = true →
        (decide ((0 : Fin 8) ∈ T) || decide ((1 : Fin 8) ∈ T)) = true := by
      simp only [Bool.or_eq_true]; rintro (h | h); exact Or.inl (himp 0 h); exact Or.inr (himp 1 h)
    have hB : (decide ((2 : Fin 8) ∈ S) || decide ((3 : Fin 8) ∈ S)) = true →
        (decide ((2 : Fin 8) ∈ T) || decide ((3 : Fin 8) ∈ T)) = true := by
      simp only [Bool.or_eq_true]; rintro (h | h); exact Or.inl (himp 2 h); exact Or.inr (himp 3 h)
    have hC : (decide ((4 : Fin 8) ∈ S) || decide ((5 : Fin 8) ∈ S)) = true →
        (decide ((4 : Fin 8) ∈ T) || decide ((5 : Fin 8) ∈ T)) = true := by
      simp only [Bool.or_eq_true]; rintro (h | h); exact Or.inl (himp 4 h); exact Or.inr (himp 5 h)
    fin_cases i
    · exact val0_core_mono _ _ _ _ _ _ _ _ _ _ hA hB hC (himp 6) (himp 7)
    · exact val0_core_mono _ _ _ _ _ _ _ _ _ _ hB hC hA (himp 6) (himp 7)
    · exact val0_core_mono _ _ _ _ _ _ _ _ _ _ hC hA hB (himp 6) (himp 7)

private lemma val1S_strict_mono (i : Fin 3) {S T : Finset (Fin 8)} (hST : S ⊂ T) :
    val1S i S < val1S i T := by
  unfold val1S
  have h1 := val0S_mono i (le_of_lt hST)
  have h2 := Finset.card_lt_card hST
  omega

private lemma val1S_le_120 (i : Fin 3) (S : Finset (Fin 8)) : val1S i S ≤ 120 := by
  unfold val1S val0S
  have h1 := val0_le_seven i (decide ((0 : Fin 8) ∈ S)) (decide ((1 : Fin 8) ∈ S))
    (decide ((2 : Fin 8) ∈ S)) (decide ((3 : Fin 8) ∈ S))
    (decide ((4 : Fin 8) ∈ S)) (decide ((5 : Fin 8) ∈ S))
    (decide ((6 : Fin 8) ∈ S)) (decide ((7 : Fin 8) ∈ S))
  have h2 : S.card ≤ 8 := by
    have := Finset.card_le_univ S; simpa using this
  omega

private lemma val1S_empty (i : Fin 3) : val1S i ∅ = 0 := by
  unfold val1S val0S val0; simp

private lemma val1S_singleton_pos (i : Fin 3) (g : Fin 8) : 0 < val1S i {g} := by
  unfold val1S; simp

private lemma val0S_le_of_val1S_le {i : Fin 3} {S T : Finset (Fin 8)}
    (h : val1S i S ≤ val1S i T) : val0S i S ≤ val0S i T := by
  unfold val1S at h
  have hS : S.card ≤ 8 := by simpa using Finset.card_le_univ S
  have hT : T.card ≤ 8 := by simpa using Finset.card_le_univ T
  omega

/-- Fast executable EFX check for an 8-good assignment to 3 agents. -/
private def valOwner (i : Fin 3) (j : Fin 3) (o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) : ℕ :=
  val0 i (o0 == j) (o1 == j) (o2 == j) (o3 == j) (o4 == j) (o5 == j) (o6 == j) (o7 == j)

private def chkPair (i j : Fin 3) (o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) : Bool :=
  let oi := valOwner i i o0 o1 o2 o3 o4 o5 o6 o7
  (o0 != j || decide (val0 i false (o1 == j) (o2 == j) (o3 == j) (o4 == j) (o5 == j) (o6 == j) (o7 == j) ≤ oi)) &&
  (o1 != j || decide (val0 i (o0 == j) false (o2 == j) (o3 == j) (o4 == j) (o5 == j) (o6 == j) (o7 == j) ≤ oi)) &&
  (o2 != j || decide (val0 i (o0 == j) (o1 == j) false (o3 == j) (o4 == j) (o5 == j) (o6 == j) (o7 == j) ≤ oi)) &&
  (o3 != j || decide (val0 i (o0 == j) (o1 == j) (o2 == j) false (o4 == j) (o5 == j) (o6 == j) (o7 == j) ≤ oi)) &&
  (o4 != j || decide (val0 i (o0 == j) (o1 == j) (o2 == j) (o3 == j) false (o5 == j) (o6 == j) (o7 == j) ≤ oi)) &&
  (o5 != j || decide (val0 i (o0 == j) (o1 == j) (o2 == j) (o3 == j) (o4 == j) false (o6 == j) (o7 == j) ≤ oi)) &&
  (o6 != j || decide (val0 i (o0 == j) (o1 == j) (o2 == j) (o3 == j) (o4 == j) (o5 == j) false (o7 == j) ≤ oi)) &&
  (o7 != j || decide (val0 i (o0 == j) (o1 == j) (o2 == j) (o3 == j) (o4 == j) (o5 == j) (o6 == j) false ≤ oi))

private def isEFX_owners (o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) : Bool :=
  chkPair 0 1 o0 o1 o2 o3 o4 o5 o6 o7 && chkPair 0 2 o0 o1 o2 o3 o4 o5 o6 o7 &&
  chkPair 1 0 o0 o1 o2 o3 o4 o5 o6 o7 && chkPair 1 2 o0 o1 o2 o3 o4 o5 o6 o7 &&
  chkPair 2 0 o0 o1 o2 o3 o4 o5 o6 o7 && chkPair 2 1 o0 o1 o2 o3 o4 o5 o6 o7

private lemma no_efx_owners_canon :
    ∀ (o0 o1 o2 o3 o4 o5 o7 : Fin 3),
      o0 ≤ o1 → o2 ≤ o3 → o4 ≤ o5 →
      isEFX_owners o0 o1 o2 o3 o4 o5 0 o7 = false := by
  decide

private lemma chkPair_swap01 (i j o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) :
    chkPair i j o1 o0 o2 o3 o4 o5 o6 o7 = chkPair i j o0 o1 o2 o3 o4 o5 o6 o7 := by
  have hcomm : ∀ a1 a2 b1 b2 c1 c2 x y,
      val0 i a2 a1 b1 b2 c1 c2 x y = val0 i a1 a2 b1 b2 c1 c2 x y := by
    intro a1 a2 b1 b2 c1 c2 x y; unfold val0; simp only [Bool.or_comm a2 a1]
  unfold chkPair valOwner
  simp only [hcomm]
  ac_rfl

private lemma chkPair_swap23 (i j o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) :
    chkPair i j o0 o1 o3 o2 o4 o5 o6 o7 = chkPair i j o0 o1 o2 o3 o4 o5 o6 o7 := by
  have hcomm : ∀ a1 a2 b1 b2 c1 c2 x y,
      val0 i a1 a2 b2 b1 c1 c2 x y = val0 i a1 a2 b1 b2 c1 c2 x y := by
    intro a1 a2 b1 b2 c1 c2 x y; unfold val0
    have h1 : (a1 || a2 || b2 || b1) = (a1 || a2 || b1 || b2) := by
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
    rw [h1, Bool.or_comm b2 b1]
  unfold chkPair valOwner
  simp only [hcomm]
  ac_rfl

private lemma chkPair_swap45 (i j o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) :
    chkPair i j o0 o1 o2 o3 o5 o4 o6 o7 = chkPair i j o0 o1 o2 o3 o4 o5 o6 o7 := by
  have hcomm : ∀ a1 a2 b1 b2 c1 c2 x y,
      val0 i a1 a2 b1 b2 c2 c1 x y = val0 i a1 a2 b1 b2 c1 c2 x y := by
    intro a1 a2 b1 b2 c1 c2 x y; unfold val0
    have h1 : (a1 || a2 || b1 || b2 || c2 || c1) = (a1 || a2 || b1 || b2 || c1 || c2) := by
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    rw [h1, Bool.or_comm c2 c1]
  unfold chkPair valOwner
  simp only [hcomm]
  ac_rfl

private lemma isEFX_owners_swap01 (o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) :
    isEFX_owners o1 o0 o2 o3 o4 o5 o6 o7 = isEFX_owners o0 o1 o2 o3 o4 o5 o6 o7 := by
  unfold isEFX_owners; simp only [chkPair_swap01]

private lemma isEFX_owners_swap23 (o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) :
    isEFX_owners o0 o1 o3 o2 o4 o5 o6 o7 = isEFX_owners o0 o1 o2 o3 o4 o5 o6 o7 := by
  unfold isEFX_owners; simp only [chkPair_swap23]

private lemma isEFX_owners_swap45 (o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) :
    isEFX_owners o0 o1 o2 o3 o5 o4 o6 o7 = isEFX_owners o0 o1 o2 o3 o4 o5 o6 o7 := by
  unfold isEFX_owners; simp only [chkPair_swap45]

private def rot3 (a : Fin 3) : Fin 3 :=
  match a with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

private lemma chkPair_rot (i j o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) :
    chkPair (rot3 i) (rot3 j) (rot3 o2) (rot3 o3) (rot3 o4) (rot3 o5) (rot3 o0) (rot3 o1) (rot3 o6) (rot3 o7) =
    chkPair i j o0 o1 o2 o3 o4 o5 o6 o7 := by
  have hrot_eq : ∀ a b : Fin 3, (rot3 a == rot3 b) = (a == b) := by decide
  have hrot_ne : ∀ a b : Fin 3, (rot3 a != rot3 b) = (a != b) := by decide
  have hval_rot : ∀ (k : Fin 3) a1 a2 b1 b2 c1 c2 x y,
      val0 (rot3 k) b1 b2 c1 c2 a1 a2 x y = val0 k a1 a2 b1 b2 c1 c2 x y := by
    intro k a1 a2 b1 b2 c1 c2 x y
    have h1 : (b1 || b2 || c1 || c2 || a1 || a2 || x || y) =
        (a1 || a2 || b1 || b2 || c1 || c2 || x || y) := by
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases x <;> cases y <;> rfl
    fin_cases k <;> (unfold val0 rot3; simp only [h1])
  unfold chkPair valOwner
  simp only [hrot_eq, hrot_ne, hval_rot]
  ac_rfl

private lemma isEFX_owners_rot (o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) :
    isEFX_owners (rot3 o2) (rot3 o3) (rot3 o4) (rot3 o5) (rot3 o0) (rot3 o1) (rot3 o6) (rot3 o7) =
    isEFX_owners o0 o1 o2 o3 o4 o5 o6 o7 := by
  unfold isEFX_owners
  have h01 : chkPair 0 1 (rot3 o2) (rot3 o3) (rot3 o4) (rot3 o5) (rot3 o0) (rot3 o1) (rot3 o6) (rot3 o7) =
      chkPair 1 2 o0 o1 o2 o3 o4 o5 o6 o7 := chkPair_rot 1 2 o0 o1 o2 o3 o4 o5 o6 o7
  have h02 : chkPair 0 2 (rot3 o2) (rot3 o3) (rot3 o4) (rot3 o5) (rot3 o0) (rot3 o1) (rot3 o6) (rot3 o7) =
      chkPair 1 0 o0 o1 o2 o3 o4 o5 o6 o7 := chkPair_rot 1 0 o0 o1 o2 o3 o4 o5 o6 o7
  have h10 : chkPair 1 0 (rot3 o2) (rot3 o3) (rot3 o4) (rot3 o5) (rot3 o0) (rot3 o1) (rot3 o6) (rot3 o7) =
      chkPair 2 1 o0 o1 o2 o3 o4 o5 o6 o7 := chkPair_rot 2 1 o0 o1 o2 o3 o4 o5 o6 o7
  have h12 : chkPair 1 2 (rot3 o2) (rot3 o3) (rot3 o4) (rot3 o5) (rot3 o0) (rot3 o1) (rot3 o6) (rot3 o7) =
      chkPair 2 0 o0 o1 o2 o3 o4 o5 o6 o7 := chkPair_rot 2 0 o0 o1 o2 o3 o4 o5 o6 o7
  have h20 : chkPair 2 0 (rot3 o2) (rot3 o3) (rot3 o4) (rot3 o5) (rot3 o0) (rot3 o1) (rot3 o6) (rot3 o7) =
      chkPair 0 1 o0 o1 o2 o3 o4 o5 o6 o7 := chkPair_rot 0 1 o0 o1 o2 o3 o4 o5 o6 o7
  have h21 : chkPair 2 1 (rot3 o2) (rot3 o3) (rot3 o4) (rot3 o5) (rot3 o0) (rot3 o1) (rot3 o6) (rot3 o7) =
      chkPair 0 2 o0 o1 o2 o3 o4 o5 o6 o7 := chkPair_rot 0 2 o0 o1 o2 o3 o4 o5 o6 o7
  rw [h01, h02, h10, h12, h20, h21]
  ac_rfl

private lemma no_efx_owners_all (o0 o1 o2 o3 o4 o5 o6 o7 : Fin 3) :
    isEFX_owners o0 o1 o2 o3 o4 o5 o6 o7 = false := by
  have hcanon : ∀ p0 p1 p2 p3 p4 p5 p7 : Fin 3,
      isEFX_owners p0 p1 p2 p3 p4 p5 0 p7 = false := by
    intro p0 p1 p2 p3 p4 p5 p7
    have h01 : ∀ q0 q1 q2 q3 q4 q5 q7 : Fin 3, q0 ≤ q1 → q2 ≤ q3 → q4 ≤ q5 →
        isEFX_owners q0 q1 q2 q3 q4 q5 0 q7 = false := no_efx_owners_canon
    by_cases c0 : p0 ≤ p1 <;> by_cases c2 : p2 ≤ p3 <;> by_cases c4 : p4 ≤ p5
    · exact h01 p0 p1 p2 p3 p4 p5 p7 c0 c2 c4
    · rw [← isEFX_owners_swap45]; exact h01 p0 p1 p2 p3 p5 p4 p7 c0 c2 (le_of_not_ge c4)
    · rw [← isEFX_owners_swap23]; exact h01 p0 p1 p3 p2 p4 p5 p7 c0 (le_of_not_ge c2) c4
    · rw [← isEFX_owners_swap23, ← isEFX_owners_swap45]; exact h01 p0 p1 p3 p2 p5 p4 p7 c0 (le_of_not_ge c2) (le_of_not_ge c4)
    · rw [← isEFX_owners_swap01]; exact h01 p1 p0 p2 p3 p4 p5 p7 (le_of_not_ge c0) c2 c4
    · rw [← isEFX_owners_swap01, ← isEFX_owners_swap45]; exact h01 p1 p0 p2 p3 p5 p4 p7 (le_of_not_ge c0) c2 (le_of_not_ge c4)
    · rw [← isEFX_owners_swap01, ← isEFX_owners_swap23]; exact h01 p1 p0 p3 p2 p4 p5 p7 (le_of_not_ge c0) (le_of_not_ge c2) c4
    · rw [← isEFX_owners_swap01, ← isEFX_owners_swap23, ← isEFX_owners_swap45]
      exact h01 p1 p0 p3 p2 p5 p4 p7 (le_of_not_ge c0) (le_of_not_ge c2) (le_of_not_ge c4)
  fin_cases o6
  · exact hcanon o0 o1 o2 o3 o4 o5 o7
  · rw [← isEFX_owners_rot]; exact hcanon _ _ _ _ _ _ _
  · rw [← isEFX_owners_rot, ← isEFX_owners_rot]; exact hcanon _ _ _ _ _ _ _

private lemma no_efx_base (X : Fin 3 → Finset (Fin 8)) (hcomp : IsCompleteAlloc X) :
    ¬ (∀ i j : Fin 3, ∀ g ∈ X j, val0S i ((X j).erase g) ≤ val0S i (X i)) := by
  intro hefx
  have hex : ∀ g : Fin 8, ∃ i : Fin 3, g ∈ X i := hcomp.2
  choose owner howner using hex
  have hmem_iff : ∀ (g : Fin 8) (j : Fin 3), g ∈ X j ↔ owner g = j := by
    intro g j
    constructor
    · intro hgj
      by_contra hne
      exact Finset.disjoint_left.mp (hcomp.1 hne) (howner g) hgj
    · rintro rfl; exact howner g
  have hdec : ∀ (g : Fin 8) (j : Fin 3), decide (g ∈ X j) = (owner g == j) := by
    intro g j
    by_cases h : owner g = j
    · subst h; simp [howner g]
    · have hnot : g ∉ X j := fun hm => h ((hmem_iff g j).mp hm)
      simp [hnot, h]
  have hdec_er : ∀ (g g0 : Fin 8) (j : Fin 3),
      decide (g ∈ (X j).erase g0) = (if g = g0 then false else (owner g == j)) := by
    intro g g0 j
    by_cases hgg : g = g0
    · subst hgg; simp
    · simp only [hgg, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true, true_and]
      exact hdec g j
  have hval_eq : ∀ i j : Fin 3,
      val0S i (X j) = valOwner i j (owner 0) (owner 1) (owner 2) (owner 3)
        (owner 4) (owner 5) (owner 6) (owner 7) := by
    intro i j; unfold val0S valOwner; simp only [hdec]
  have hchk_true : ∀ i j : Fin 3,
      let oi := valOwner i i (owner 0) (owner 1) (owner 2) (owner 3) (owner 4) (owner 5) (owner 6) (owner 7)
      ∀ g0 : Fin 8, owner g0 = j →
        val0 i
          (if (0 : Fin 8) = g0 then false else (owner 0 == j))
          (if (1 : Fin 8) = g0 then false else (owner 1 == j))
          (if (2 : Fin 8) = g0 then false else (owner 2 == j))
          (if (3 : Fin 8) = g0 then false else (owner 3 == j))
          (if (4 : Fin 8) = g0 then false else (owner 4 == j))
          (if (5 : Fin 8) = g0 then false else (owner 5 == j))
          (if (6 : Fin 8) = g0 then false else (owner 6 == j))
          (if (7 : Fin 8) = g0 then false else (owner 7 == j)) ≤ oi := by
    intro i j oi g0 hg0
    have hmem : g0 ∈ X j := (hmem_iff g0 j).mpr hg0
    have hle := hefx i j g0 hmem
    rw [hval_eq i i] at hle
    unfold val0S at hle
    simp only [hdec_er] at hle
    exact hle
  have hpair : ∀ i j : Fin 3,
      chkPair i j (owner 0) (owner 1) (owner 2) (owner 3) (owner 4) (owner 5) (owner 6) (owner 7) = true := by
    intro i j
    unfold chkPair
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : owner 0 = j
      · right; simpa using hchk_true i j 0 h
      · left; exact h
    · by_cases h : owner 1 = j
      · right; simpa using hchk_true i j 1 h
      · left; exact h
    · by_cases h : owner 2 = j
      · right; simpa using hchk_true i j 2 h
      · left; exact h
    · by_cases h : owner 3 = j
      · right; simpa using hchk_true i j 3 h
      · left; exact h
    · by_cases h : owner 4 = j
      · right; simpa using hchk_true i j 4 h
      · left; exact h
    · by_cases h : owner 5 = j
      · right; simpa using hchk_true i j 5 h
      · left; exact h
    · by_cases h : owner 6 = j
      · right; simpa using hchk_true i j 6 h
      · left; exact h
    · by_cases h : owner 7 = j
      · right; simpa using hchk_true i j 7 h
      · left; exact h
  have htrue : isEFX_owners (owner 0) (owner 1) (owner 2) (owner 3)
      (owner 4) (owner 5) (owner 6) (owner 7) = true := by
    unfold isEFX_owners
    simp only [hpair, Bool.and_self]
  rw [no_efx_owners_all] at htrue
  exact Bool.false_ne_true htrue

/-! ### Ordinal weighted-coverage representation on `(3, 8)` (Lemma 3.7) -/

private noncomputable def Ffun (i : Fin 3) (S : Finset (Fin 8)) : ℝ :=
  (256 : ℝ) ^ (120 - val1S i S)

private noncomputable def ωRaw (i : Fin 3) (T : Finset (Fin 8)) : ℝ :=
  ∑ R ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun R => T ⊆ R),
    (-1 : ℝ) ^ (R \ T).card * Ffun i R

private noncomputable def ωFeat (i : Fin 3) (T : Finset (Fin 8)) : ℝ :=
  if T = Finset.univ then 0 else ωRaw i T

private lemma sum_neg_one_pow_powerset {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hmap : ∑ U ∈ s.powerset.image (insert a), (-1 : ℝ) ^ U.card =
          - ∑ U ∈ s.powerset, (-1 : ℝ) ^ U.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun U hU => ?_)
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          rw [Finset.card_insert_of_notMem haU, pow_succ]; ring
        · intro U1 hU1 U2 hU2 heq
          have ha1 : a ∉ U1 := fun h => ha (Finset.mem_powerset.mp hU1 h)
          have ha2 : a ∉ U2 := fun h => ha (Finset.mem_powerset.mp hU2 h)
          have := congr_arg (fun X => X.erase a) heq
          rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at this
      rw [hmap, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro U h1 h2
      rcases Finset.mem_image.mp h2 with ⟨V, _, rfl⟩
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a V))

private lemma sum_neg_one_pow_interval {α : Type*} [DecidableEq α] [Fintype α]
    (S R : Finset α) (hSR : S ⊆ R) :
    ∑ T ∈ (Finset.univ : Finset (Finset α)).filter (fun T => S ⊆ T ∧ T ⊆ R),
      (-1 : ℝ) ^ (R \ T).card = if S = R then 1 else 0 := by
  have hbij : ∑ T ∈ (Finset.univ : Finset (Finset α)).filter (fun T => S ⊆ T ∧ T ⊆ R),
      (-1 : ℝ) ^ (R \ T).card = ∑ U ∈ (R \ S).powerset, (-1 : ℝ) ^ U.card := by
    refine Finset.sum_bij (fun T _ => R \ T) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T hT
      simp only [mem_filter, mem_univ, true_and, mem_powerset] at hT ⊢
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hxS => hx.2 (hT.1 hxS)⟩
    · intro T1 hT1 T2 hT2 heq
      simp only [mem_filter, mem_univ, true_and] at hT1 hT2
      have h1 : R \ (R \ T1) = T1 := Finset.sdiff_sdiff_eq_self hT1.2
      have h2 : R \ (R \ T2) = T2 := Finset.sdiff_sdiff_eq_self hT2.2
      rw [← h1, ← h2, heq]
    · intro U hU
      rw [Finset.mem_powerset] at hU
      refine ⟨R \ U, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        refine ⟨?_, Finset.sdiff_subset⟩
        intro x hxS
        rw [Finset.mem_sdiff]
        exact ⟨hSR hxS, fun hxU => (Finset.mem_sdiff.mp (hU hxU)).2 hxS⟩
      · exact Finset.sdiff_sdiff_eq_self (hU.trans Finset.sdiff_subset)
  rw [hbij, sum_neg_one_pow_powerset]
  have heq_iff : R \ S = ∅ ↔ S = R := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hSR h, fun h => h ▸ Finset.Subset.refl _⟩
  simp only [heq_iff]

private lemma sum_ωRaw_superset (i : Fin 3) (S : Finset (Fin 8)) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun T => S ⊆ T), ωRaw i T = Ffun i S := by
  unfold ωRaw
  have hrewrite :
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun T => S ⊆ T),
        ∑ R ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun R => T ⊆ R),
          (-1 : ℝ) ^ (R \ T).card * Ffun i R =
      ∑ T : Finset (Fin 8), ∑ R : Finset (Fin 8),
        if S ⊆ T ∧ T ⊆ R then (-1 : ℝ) ^ (R \ T).card * Ffun i R else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    by_cases hST : S ⊆ T
    · simp only [hST, ↓reduceIte, true_and, Finset.sum_filter]
    · simp only [hST, ↓reduceIte, false_and, Finset.sum_const_zero]
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ R : Finset (Fin 8),
      (∑ T : Finset (Fin 8), if S ⊆ T ∧ T ⊆ R then (-1 : ℝ) ^ (R \ T).card * Ffun i R else 0) =
      if S = R then Ffun i R else 0 := by
    intro R
    by_cases hSR : S ⊆ R
    · rw [← Finset.sum_filter, ← Finset.sum_mul, sum_neg_one_pow_interval S R hSR]
      split_ifs <;> ring
    · have hzero : ∀ T : Finset (Fin 8),
          (if S ⊆ T ∧ T ⊆ R then (-1 : ℝ) ^ (R \ T).card * Ffun i R else 0) = 0 := by
        intro T; rw [if_neg]; rintro ⟨h1, h2⟩; exact hSR (h1.trans h2)
      rw [Finset.sum_congr rfl (fun T _ => hzero T), Finset.sum_const_zero, if_neg]
      intro h; subst h; exact hSR (Finset.Subset.refl _)
  rw [Finset.sum_congr rfl (fun R _ => hinner R)]
  simp

private lemma ωFeat_nonneg (i : Fin 3) (T : Finset (Fin 8)) : 0 ≤ ωFeat i T := by
  unfold ωFeat
  by_cases hTu : T = Finset.univ
  · rw [if_pos hTu]
  · rw [if_neg hTu]
    unfold ωRaw
    set sup := (Finset.univ : Finset (Finset (Fin 8))).filter (fun R => T ⊆ R)
    have hTmem : T ∈ sup := by simp [sup]
    rw [← Finset.add_sum_erase sup _ hTmem]
    have hdiag : (-1 : ℝ) ^ (T \ T).card * Ffun i T = Ffun i T := by simp
    rw [hdiag]
    have hterm_ge : ∀ R ∈ sup.erase T,
        -(Ffun i T / 256) ≤ (-1 : ℝ) ^ (R \ T).card * Ffun i R := by
      intro R hR
      have hne : R ≠ T := (Finset.mem_erase.mp hR).1
      have hsub : T ⊆ R := (Finset.mem_filter.mp (Finset.mem_erase.mp hR).2).2
      have hssub : T ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
      have hlt := val1S_strict_mono i hssub
      have h120R := val1S_le_120 i R
      have h120T := val1S_le_120 i T
      have hpow_le : (256 : ℝ) ^ (120 - val1S i R) * 256 ≤ (256 : ℝ) ^ (120 - val1S i T) := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hFR_le : Ffun i R ≤ Ffun i T / 256 := by
        unfold Ffun; linarith
      have hFR_nn : 0 ≤ Ffun i R := by unfold Ffun; positivity
      rcases Nat.even_or_odd (R \ T).card with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : (-1 : ℝ) ^ (R \ T).card = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
        rw [h1, one_mul]; linarith
      · have h1 : (-1 : ℝ) ^ (R \ T).card = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
        rw [h1]; linarith
    have hsum_ge : -((sup.erase T).card : ℝ) * (Ffun i T / 256) ≤
        ∑ R ∈ sup.erase T, (-1 : ℝ) ^ (R \ T).card * Ffun i R := by
      calc -((sup.erase T).card : ℝ) * (Ffun i T / 256)
          = ∑ _R ∈ sup.erase T, -(Ffun i T / 256) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ R ∈ sup.erase T, (-1 : ℝ) ^ (R \ T).card * Ffun i R :=
            Finset.sum_le_sum hterm_ge
    have hcard_le : (sup.erase T).card ≤ 255 := by
      have h1 : (sup.erase T).card = sup.card - 1 := Finset.card_erase_of_mem hTmem
      have h2 : sup.card ≤ 256 := by
        have := Finset.card_le_univ sup
        simpa [Fintype.card_finset, Fintype.card_fin] using this
      have h3 : 1 ≤ sup.card := Finset.one_le_card.mpr ⟨T, hTmem⟩
      omega
    have hcard_R : ((sup.erase T).card : ℝ) ≤ 255 := by exact_mod_cast hcard_le
    have hFT_nn : 0 ≤ Ffun i T := by unfold Ffun; positivity
    nlinarith

private lemma sum_ωFeat_covered (i : Fin 3) (S : Finset (Fin 8)) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun T => ¬ S ⊆ T), ωFeat i T =
      (256 : ℝ) ^ 120 - (256 : ℝ) ^ (120 - val1S i S) := by
  have hsup : ∀ A : Finset (Fin 8),
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun T => A ⊆ T), ωFeat i T =
        Ffun i A - Ffun i Finset.univ := by
    intro A
    have hu_mem : (Finset.univ : Finset (Fin 8)) ∈
        (Finset.univ : Finset (Finset (Fin 8))).filter (fun T => A ⊆ T) := by simp
    have h1 := sum_ωRaw_superset i A
    rw [← Finset.add_sum_erase _ _ hu_mem] at h1 ⊢
    have hraw_u : ωRaw i Finset.univ = Ffun i Finset.univ := by
      unfold ωRaw
      have hfu : (Finset.univ : Finset (Finset (Fin 8))).filter (fun R => Finset.univ ⊆ R) = {Finset.univ} := by
        ext R; simp only [mem_filter, mem_univ, true_and, mem_singleton, Finset.univ_subset_iff]
      rw [hfu]; simp
    have hfeat_u : ωFeat i Finset.univ = 0 := by unfold ωFeat; simp
    have hagree : ∑ T ∈ ((Finset.univ : Finset (Finset (Fin 8))).filter (fun T => A ⊆ T)).erase Finset.univ, ωFeat i T =
        ∑ T ∈ ((Finset.univ : Finset (Finset (Fin 8))).filter (fun T => A ⊆ T)).erase Finset.univ, ωRaw i T := by
      refine Finset.sum_congr rfl (fun T hT => ?_)
      unfold ωFeat; rw [if_neg (Finset.mem_erase.mp hT).1]
    rw [hfeat_u, zero_add, hagree]
    linarith
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin 8))))
    (p := fun T => S ⊆ T) (f := fun T => ωFeat i T)
  have hall : ∑ T : Finset (Fin 8), ωFeat i T = Ffun i ∅ - Ffun i Finset.univ := by
    have h := hsup ∅
    simpa using h
  rw [hall, hsup S] at hpart
  unfold Ffun at hpart
  rw [val1S_empty, Nat.sub_zero] at hpart
  linarith

private lemma cov_val_le_iff (i : Fin 3) (S T : Finset (Fin 8)) :
    (256 : ℝ) ^ 120 - (256 : ℝ) ^ (120 - val1S i S) ≤
    (256 : ℝ) ^ 120 - (256 : ℝ) ^ (120 - val1S i T) ↔ val1S i S ≤ val1S i T := by
  have hS := val1S_le_120 i S
  have hT := val1S_le_120 i T
  constructor
  · intro h
    have hpow : (256 : ℝ) ^ (120 - val1S i T) ≤ (256 : ℝ) ^ (120 - val1S i S) := by linarith
    by_contra hlt
    have hgt : 120 - val1S i S < 120 - val1S i T := by omega
    have hstrict : (256 : ℝ) ^ (120 - val1S i S) < (256 : ℝ) ^ (120 - val1S i T) :=
      pow_lt_pow_right₀ (by norm_num) hgt
    linarith
  · intro h
    have hpow : (256 : ℝ) ^ (120 - val1S i T) ≤ (256 : ℝ) ^ (120 - val1S i S) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

/-! ### Main Theorem: lift `(3, 8)` weighted coverage to all `n ≥ 3, m ≥ n + 5` (Lemma 3.5) -/

theorem _root_.solution (n m : ℕ) (hn : 3 ≤ n) (hm : n + 5 ≤ m) :
    ∃ v : Valuations n m, IsWeightedCoverage v ∧ ¬ HasCompleteEFX v := by
  -- Feature space: (Fin 3 × Finset (Fin 8)) ⊕ Fin (n - 3) ≃ Fin (3 * 256 + (n - 3))
  let eFeat : (Fin 3 × Finset (Fin 8)) ⊕ Fin (n - 3) ≃ Fin (3 * 256 + (n - 3)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_finset])
  let L : ℝ := (256 : ℝ) ^ 120 + 1
  let wSum : (Fin 3 × Finset (Fin 8)) ⊕ Fin (n - 3) → ℝ := fun f =>
    match f with
    | Sum.inl (i, T) => ωFeat i T
    | Sum.inr _ => L
  let w : Fin (3 * 256 + (n - 3)) → ℝ := fun f => wSum (eFeat.symm f)
  have hw_nn : ∀ f, 0 ≤ w f := by
    intro f
    dsimp [w, wSum]
    cases h : eFeat.symm f with
    | inl p => exact ωFeat_nonneg p.1 p.2
    | inr _ => dsimp [L]; positivity
  let idx3 : Fin n → Fin 3 := fun i =>
    if h : i.val < 3 then ⟨i.val, h⟩ else ⟨2, by omega⟩
  let Csum : Fin n → Fin m → Finset ((Fin 3 × Finset (Fin 8)) ⊕ Fin (n - 3)) := fun i g =>
    if hg : g.val < 8 then
      ((Finset.univ : Finset (Finset (Fin 8))).filter (fun T => (⟨g.val, hg⟩ : Fin 8) ∉ T)).image
        (fun T => Sum.inl (idx3 i, T))
    else if hg2 : g.val < n + 5 then
      if 2 ≤ i.val then {Sum.inr ⟨g.val - 8, by omega⟩} else ∅
    else ∅
  let C : Fin n → Fin m → Finset (Fin (3 * 256 + (n - 3))) := fun i g =>
    (Csum i g).image eFeat
  let v : Valuations n m := fun i S => ∑ f ∈ S.biUnion (C i), w f
  refine ⟨v, ⟨3 * 256 + (n - 3), w, C, hw_nn, fun _ _ => rfl⟩, ?_⟩
  -- Compute v i S cleanly in terms of G-part and H-part
  let restrG : Finset (Fin m) → Finset (Fin 8) := fun S =>
    (Finset.univ : Finset (Fin 8)).filter (fun g => (⟨g.val, by omega⟩ : Fin m) ∈ S)
  let restrH : Finset (Fin m) → Finset (Fin (n - 3)) := fun S =>
    (Finset.univ : Finset (Fin (n - 3))).filter (fun h => (⟨h.val + 8, by omega⟩ : Fin m) ∈ S)
  have hv_eq : ∀ (i : Fin n) (S : Finset (Fin m)),
      v i S = ((256 : ℝ) ^ 120 - (256 : ℝ) ^ (120 - val1S (idx3 i) (restrG S))) +
        (if 2 ≤ i.val then ((restrH S).card : ℝ) * L else 0) := by
    intro i S
    dsimp only [v]
    have hbi_eq : S.biUnion (C i) = (S.biUnion (Csum i)).image eFeat := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_image, C]
      constructor
      · rintro ⟨g, hg, ⟨x, hx, rfl⟩⟩; exact ⟨x, ⟨g, hg, hx⟩, rfl⟩
      · rintro ⟨x, ⟨g, hg, hx⟩, rfl⟩; exact ⟨g, hg, ⟨x, hx, rfl⟩⟩
    rw [hbi_eq, Finset.sum_image (fun _ _ _ _ h => eFeat.injective h)]
    have hw_simp : ∀ x, w (eFeat x) = wSum x := fun x => by simp [w]
    simp_rw [hw_simp]
    -- Split S.biUnion (Csum i) into Sum.inl part and Sum.inr part
    let A_inl : Finset ((Fin 3 × Finset (Fin 8)) ⊕ Fin (n - 3)) :=
      ((Finset.univ : Finset (Finset (Fin 8))).filter (fun T => ¬ restrG S ⊆ T)).image
        (fun T => Sum.inl (idx3 i, T))
    let A_inr : Finset ((Fin 3 × Finset (Fin 8)) ⊕ Fin (n - 3)) :=
      if 2 ≤ i.val then (restrH S).image Sum.inr else ∅
    have hunion : S.biUnion (Csum i) = A_inl ∪ A_inr := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, A_inl, A_inr]
      cases x with
      | inl p =>
        rcases p with ⟨j, T⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                   Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq]
        have hnot_inr : Sum.inl (j, T) ∉ (if 2 ≤ i.val then (restrH S).image Sum.inr else ∅) := by
          split_ifs <;> simp
        simp only [hnot_inr, or_false]
        constructor
        · rintro ⟨g, hgS, hgC⟩
          dsimp [Csum] at hgC
          split_ifs at hgC with h1 h2 h3
          · rcases Finset.mem_image.mp hgC with ⟨T', hT', heq⟩
            simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            refine ⟨T', ?_, rfl, rfl⟩
            intro hsub
            have hmem : (⟨g.val, h1⟩ : Fin 8) ∈ restrG S := by
              simp [restrG, hgS]
            exact (Finset.mem_filter.mp hT').2 (hsub hmem)
          · simp at hgC
          · simp at hgC
          · simp at hgC
        · rintro ⟨T', hnot, rfl, rfl⟩
          rw [Finset.not_subset] at hnot
          rcases hnot with ⟨g8, hg8S, hg8nT⟩
          have hgS : (⟨g8.val, by omega⟩ : Fin m) ∈ S := (Finset.mem_filter.mp hg8S).2
          refine ⟨⟨g8.val, by omega⟩, hgS, ?_⟩
          dsimp [Csum]
          rw [dif_pos g8.isLt]
          exact Finset.mem_image.mpr ⟨T', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg8nT⟩, rfl⟩
      | inr h =>
        have hnot_inl : Sum.inr h ∉
            ((Finset.univ : Finset (Finset (Fin 8))).filter (fun T => ¬ restrG S ⊆ T)).image
              (fun T => Sum.inl (idx3 i, T)) := by simp
        simp only [hnot_inl, false_or]
        constructor
        · rintro ⟨g, hgS, hgC⟩
          dsimp [Csum] at hgC
          split_ifs at hgC with h1 h2 h3
          · simp at hgC
          · simp only [Finset.mem_singleton, Sum.inr.injEq, Fin.ext_iff] at hgC
            rw [if_pos h3, Finset.mem_image]
            refine ⟨h, ?_, rfl⟩
            simp only [restrH, Finset.mem_filter, Finset.mem_univ, true_and]
            have hgeq : (⟨h.val + 8, by omega⟩ : Fin m) = g := Fin.ext (by dsimp; omega)
            rwa [hgeq]
          · simp at hgC
          · simp at hgC
        · intro hmem
          by_cases hi2 : 2 ≤ i.val
          · rw [if_pos hi2, Finset.mem_image] at hmem
            rcases hmem with ⟨h', hh', heq⟩
            cases heq
            have hgS : (⟨h.val + 8, by omega⟩ : Fin m) ∈ S := (Finset.mem_filter.mp hh').2
            refine ⟨⟨h.val + 8, by omega⟩, hgS, ?_⟩
            dsimp [Csum]
            have hhlt := h.isLt
            rw [dif_pos (by omega), if_pos hi2]
            simp
          · rw [if_neg hi2] at hmem; simp at hmem
    have hdisj : Disjoint A_inl A_inr := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      dsimp only [A_inl, A_inr] at h1 h2
      rcases Finset.mem_image.mp h1 with ⟨T, _, rfl⟩
      split_ifs at h2 <;> simp at h2
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · dsimp only [A_inl]
      rw [Finset.sum_image]
      · simpa [wSum] using sum_ωFeat_covered (idx3 i) (restrG S)
      · intro T1 _ T2 _ h; injection h with h'; injection h'
    · dsimp only [A_inr]
      split_ifs with hi2
      · rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
        simp [wSum, nsmul_eq_mul]
      · simp
  -- Now prove ¬ HasCompleteEFX v
  rintro ⟨X, hcomp, hefx⟩
  -- Step A: among agents with 2 ≤ i.val (there are n - 2 of them), some i* gets no good in H (only n - 3 goods in H)
  let C_agents : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 2 ≤ i.val)
  have hC_card : C_agents.card = n - 2 := by
    have hbij : C_agents = (Ico 2 n).attach.image (fun ⟨k, hk⟩ => (⟨k, (Finset.mem_Ico.mp hk).2⟩ : Fin n)) := by
      ext i
      simp only [C_agents, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_Ico]
      constructor
      · intro hi; exact ⟨i.val, ⟨hi, i.isLt⟩, Fin.ext rfl⟩
      · rintro ⟨k, ⟨hk2, _⟩, rfl⟩; exact hk2
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Subtype.ext (congr_arg Fin.val h)
  have hex_i_star : ∃ i_star : Fin n, 2 ≤ i_star.val ∧ restrH (X i_star) = ∅ := by
    by_contra hall
    push Not at hall
    have hcard_ge : ∀ i ∈ C_agents, 1 ≤ (restrH (X i)).card := by
      intro i hi
      exact Finset.one_le_card.mpr (hall i (Finset.mem_filter.mp hi).2)
    have hsum_ge : n - 2 ≤ ∑ i ∈ C_agents, (restrH (X i)).card := by
      calc n - 2 = ∑ _i ∈ C_agents, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hC_card]
        _ ≤ ∑ i ∈ C_agents, (restrH (X i)).card := Finset.sum_le_sum hcard_ge
    have hdisj_H : (C_agents : Set (Fin n)).PairwiseDisjoint (fun i => restrH (X i)) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro h hi hj
      exact Finset.disjoint_left.mp (hcomp.1 hij)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hsum_le : ∑ i ∈ C_agents, (restrH (X i)).card ≤ n - 3 := by
      rw [← Finset.card_biUnion hdisj_H]
      have := Finset.card_le_univ (C_agents.biUnion (fun i => restrH (X i)))
      simpa using this
    omega
  obtain ⟨i_star, hi_star2, hi_starH⟩ := hex_i_star
  have hv_istar_lt : v i_star (X i_star) < L := by
    rw [hv_eq, hi_starH, if_pos hi_star2]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    have hpos : (0 : ℝ) < (256 : ℝ) ^ (120 - val1S (idx3 i_star) (restrG (X i_star))) := by positivity
    dsimp [L]; linarith
  -- Step B: Any bundle containing a good h ∈ H must be the singleton {h}
  have hH_singleton : ∀ (j : Fin n) (h : Fin (n - 3)),
      (⟨h.val + 8, by omega⟩ : Fin m) ∈ X j → X j = {⟨h.val + 8, by omega⟩} := by
    intro j h hj
    by_contra hne
    have hex_other : ∃ g' ∈ X j, g' ≠ (⟨h.val + 8, by omega⟩ : Fin m) := by
      by_contra hno
      push Not at hno
      apply hne
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => hno x hx, fun hx => hx ▸ hj⟩
    obtain ⟨g', hg'j, hg'ne⟩ := hex_other
    have hh_mem : h ∈ restrH ((X j).erase g') := by
      simp only [restrH, mem_filter, mem_univ, true_and, Finset.mem_erase]
      exact ⟨hg'ne.symm, hj⟩
    have hcard_pos : 1 ≤ (restrH ((X j).erase g')).card := Finset.one_le_card.mpr ⟨h, hh_mem⟩
    have hv_ge : L ≤ v i_star ((X j).erase g') := by
      rw [hv_eq, if_pos hi_star2]
      have h1 : (0 : ℝ) ≤ (256 : ℝ) ^ 120 - (256 : ℝ) ^ (120 - val1S (idx3 i_star) (restrG ((X j).erase g'))) := by
        have hle : (256 : ℝ) ^ (120 - val1S (idx3 i_star) (restrG ((X j).erase g'))) ≤ (256 : ℝ) ^ 120 :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        linarith
      have h2 : (1 : ℝ) ≤ ((restrH ((X j).erase g')).card : ℝ) := by exact_mod_cast hcard_pos
      have hL_nn : (0 : ℝ) ≤ L := by dsimp [L]; positivity
      nlinarith
    have hle := hefx i_star j g' hg'j
    linarith
  -- Every h ∈ Fin (n - 3) has a unique owner ownH h with X (ownH h) = {h + 8}
  have hex_H : ∀ h : Fin (n - 3), ∃ j : Fin n, (⟨h.val + 8, by omega⟩ : Fin m) ∈ X j :=
    fun h => hcomp.2 ⟨h.val + 8, by omega⟩
  choose ownH hownH using hex_H
  have hownH_sing : ∀ h : Fin (n - 3), X (ownH h) = {⟨h.val + 8, by omega⟩} :=
    fun h => hH_singleton (ownH h) h (hownH h)
  have hownH_inj : Function.Injective ownH := by
    intro h1 h2 heq
    have hs : ({(⟨h1.val + 8, by omega⟩ : Fin m)} : Finset (Fin m)) = {⟨h2.val + 8, by omega⟩} := by
      rw [← hownH_sing h1, heq, hownH_sing h2]
    have hpt := Finset.singleton_injective hs
    have hval := congr_arg Fin.val hpt
    dsimp at hval
    exact Fin.ext (by omega)
  -- Step C: Neither agent 0 nor agent 1 can be in the image of ownH
  let H_agents : Finset (Fin n) := Finset.univ.image ownH
  have hH_agents_card : H_agents.card = n - 3 := by
    rw [Finset.card_image_of_injective _ hownH_inj]; simp
  let rem_agents : Finset (Fin n) := Finset.univ \ H_agents
  have hrem_card : rem_agents.card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hH_agents_card]
    omega
  have hG_covered : ∀ g : Fin 8, ∃ j ∈ rem_agents, (⟨g.val, by omega⟩ : Fin m) ∈ X j := by
    intro g
    obtain ⟨j, hj⟩ := hcomp.2 ⟨g.val, by omega⟩
    refine ⟨j, ?_, hj⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hjH
    rcases Finset.mem_image.mp hjH with ⟨h, _, rfl⟩
    rw [hownH_sing h, Finset.mem_singleton, Fin.ext_iff] at hj
    dsimp at hj; omega
  have hex_big_G : ∃ j ∈ rem_agents, 2 ≤ (restrG (X j)).card := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ j ∈ rem_agents, (restrG (X j)).card ≤ 3 := by
      calc ∑ j ∈ rem_agents, (restrG (X j)).card
          ≤ ∑ _j ∈ rem_agents, 1 := Finset.sum_le_sum (fun j hj => by have := hno j hj; omega)
        _ = 3 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hrem_card]
    have hdisj_G : (rem_agents : Set (Fin n)).PairwiseDisjoint (fun j => restrG (X j)) := by
      intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g h1 h2
      exact Finset.disjoint_left.mp (hcomp.1 hne)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hbi_eq : rem_agents.biUnion (fun j => restrG (X j)) = Finset.univ := by
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, restrG, Finset.mem_filter, true_and]
      exact hG_covered g
    have hcard8 : 8 ≤ ∑ j ∈ rem_agents, (restrG (X j)).card := by
      rw [← Finset.card_biUnion hdisj_G, hbi_eq]; simp
    omega
  have h01_not_H : ∀ a : Fin n, a.val < 2 → a ∉ H_agents := by
    intro a ha haH
    rcases Finset.mem_image.mp haH with ⟨h, _, rfl⟩
    have hv_a0 : v (ownH h) (X (ownH h)) = 0 := by
      rw [hv_eq, if_neg (by omega), add_zero]
      have hG_emp : restrG (X (ownH h)) = ∅ := by
        rw [hownH_sing h]
        ext g; simp only [restrG, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Finset.notMem_empty, iff_false]
        omega
      rw [hG_emp, val1S_empty]; simp
    obtain ⟨j, _, hj2⟩ := hex_big_G
    obtain ⟨g1, hg1, g2, hg2, hg12⟩ := Finset.one_lt_card.mp (show 1 < (restrG (X j)).card by omega)
    have hg1_mem : (⟨g1.val, by omega⟩ : Fin m) ∈ X j := (Finset.mem_filter.mp hg1).2
    have hg2_mem : (⟨g2.val, by omega⟩ : Fin m) ∈ X j := (Finset.mem_filter.mp hg2).2
    have hg2_er : g2 ∈ restrG ((X j).erase ⟨g1.val, by omega⟩) := by
      simp only [restrG, mem_filter, mem_univ, true_and, Finset.mem_erase, Fin.ext_iff]
      exact ⟨fun h => hg12 (Fin.ext (congr_arg Fin.val h).symm), hg2_mem⟩
    have hv_pos : 0 < v (ownH h) ((X j).erase ⟨g1.val, by omega⟩) := by
      rw [hv_eq, if_neg (by omega), add_zero]
      have hsub : {g2} ⊆ restrG ((X j).erase ⟨g1.val, by omega⟩) := Finset.singleton_subset_iff.mpr hg2_er
      have hv1_pos : 0 < val1S (idx3 (ownH h)) (restrG ((X j).erase ⟨g1.val, by omega⟩)) := by
        have h1 := val1S_singleton_pos (idx3 (ownH h)) g2
        by_cases heq : {g2} = restrG ((X j).erase ⟨g1.val, by omega⟩)
        · rw [← heq]; exact h1
        · exact lt_trans h1 (val1S_strict_mono _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩))
      have hle := val1S_le_120 (idx3 (ownH h)) (restrG ((X j).erase ⟨g1.val, by omega⟩))
      have hpow_lt : (256 : ℝ) ^ (120 - val1S (idx3 (ownH h)) (restrG ((X j).erase ⟨g1.val, by omega⟩))) < (256 : ℝ) ^ 120 :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    have hle := hefx (ownH h) j ⟨g1.val, by omega⟩ hg1_mem
    linarith
  -- Step D: rem_agents = {0, 1, i_star} and their G-restrictions form a complete EFX allocation for val0S!
  have ha0_rem : (⟨0, by omega⟩ : Fin n) ∈ rem_agents :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h01_not_H ⟨0, by omega⟩ (by dsimp; omega)⟩
  have ha1_rem : (⟨1, by omega⟩ : Fin n) ∈ rem_agents :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h01_not_H ⟨1, by omega⟩ (by dsimp; omega)⟩
  have histar_rem : i_star ∈ rem_agents := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hH => ?_⟩
    rcases Finset.mem_image.mp hH with ⟨h, _, heq⟩
    have hh_mem : h ∈ restrH (X i_star) := by
      simp only [restrH, mem_filter, mem_univ, true_and]
      rw [← heq]; exact hownH h
    rw [hi_starH] at hh_mem
    exact Finset.notMem_empty h hh_mem
  have hrem_eq : rem_agents = {(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩, i_star} := by
    have hsub : ({(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩, i_star} : Finset (Fin n)) ⊆ rem_agents := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩, i_star} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hrem_card, hc3])).symm
  have hrem_noH : ∀ j ∈ rem_agents, restrH (X j) = ∅ := by
    intro j hj
    ext h
    simp only [restrH, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hjh
    have heq : j = ownH h := by
      by_contra hne
      exact Finset.disjoint_left.mp (hcomp.1 hne) hjh (hownH h)
    have hjH : j ∈ H_agents := heq ▸ Finset.mem_image_of_mem ownH (Finset.mem_univ h)
    exact (Finset.mem_sdiff.mp hj).2 hjH
  let pick : Fin 3 → Fin n := fun a =>
    match a with
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => i_star
  have hpick_rem : ∀ a : Fin 3, pick a ∈ rem_agents := by
    intro a; fin_cases a <;> assumption
  have hpick_inj : Function.Injective pick := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [pick, Fin.ext_iff] at h ⊢ <;> omega
  have hpick_idx : ∀ a : Fin 3, idx3 (pick a) = a := by
    intro a
    fin_cases a
    · simp [pick, idx3]
    · simp [pick, idx3]
    · simp only [pick, idx3]
      split_ifs with h
      · exact Fin.ext (by dsimp; omega)
      · rfl
  let Y : Fin 3 → Finset (Fin 8) := fun a => restrG (X (pick a))
  have hY_comp : IsCompleteAlloc Y := by
    constructor
    · intro a b hab
      rw [Finset.disjoint_left]
      intro g ha hb
      exact Finset.disjoint_left.mp (hcomp.1 (fun h => hab (hpick_inj h)))
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    · intro g
      obtain ⟨j, hj_rem, hjg⟩ := hG_covered g
      rw [hrem_eq] at hj_rem
      simp only [mem_insert, mem_singleton] at hj_rem
      rcases hj_rem with rfl | rfl | rfl
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjg⟩⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjg⟩⟩
      · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjg⟩⟩
  apply no_efx_base Y hY_comp
  intro a b g hg
  have hgX : (⟨g.val, by omega⟩ : Fin m) ∈ X (pick b) := (Finset.mem_filter.mp hg).2
  have hle_v := hefx (pick a) (pick b) ⟨g.val, by omega⟩ hgX
  have hHa : restrH (X (pick a)) = ∅ := hrem_noH (pick a) (hpick_rem a)
  have hHb : restrH ((X (pick b)).erase ⟨g.val, by omega⟩) = ∅ := by
    have hsub : restrH ((X (pick b)).erase ⟨g.val, by omega⟩) ⊆ restrH (X (pick b)) := by
      intro h hh; simp only [restrH, mem_filter, mem_univ, true_and] at hh ⊢; exact Finset.erase_subset _ _ hh
    rw [hrem_noH (pick b) (hpick_rem b)] at hsub
    exact Finset.subset_empty.mp hsub
  have hGer : restrG ((X (pick b)).erase ⟨g.val, by omega⟩) = (Y b).erase g := by
    ext g'
    simp only [Y, restrG, mem_filter, mem_univ, true_and, Finset.mem_erase]
    exact and_congr_left (fun _ => ⟨fun h heq => h (heq ▸ rfl), fun h heq => h (Fin.ext (congr_arg (Fin.val : Fin m → ℕ) heq))⟩)
  rw [hv_eq, hv_eq, hHa, hHb, hGer, hpick_idx a] at hle_v
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, ite_self, add_zero] at hle_v
  exact val0S_le_of_val1S_le ((cov_val_le_iff a _ _).mp hle_v)

end CuiWangWei2026
