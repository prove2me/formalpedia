-- Prove2me | solution 1 for EuclideanMeanWidthCore.directional_width_laws_any_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:58:51.401542+00:00
-- url     : https://prove2.me/submissions/35d4eab5-41b0-4841-b501-d055fc0b3667

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T
import Theorems.hex_92.hex_44.Thm_EuclideanMeanWidthCore_le_maxFin
import Theorems.hex_37.hex_4f.Thm_EuclideanMeanWidthCore_maxFin_add_const
import Theorems.hex_76.hex_2a.Thm_EuclideanMeanWidthCore_maxFin_mul_nonneg
import Theorems.hex_95.hex_fc.Thm_EuclideanMeanWidthCore_minFin_add_const
import Theorems.hex_92.hex_8b.Thm_EuclideanMeanWidthCore_minFin_le
import Theorems.hex_7f.hex_38.Thm_EuclideanMeanWidthCore_minFin_mul_nonneg

open EuclideanMeanWidthCore

theorem solution (n m : Nat)
    (S : Fin (n + 1) → Int × Int) (T : Fin (m + 1) → Int × Int)
    (u t : Int × Int) (c : Int) (hc : 0 ≤ c) :
    (0 ≤ dirWidth2D n S u) ∧
    (dirWidth2D n (fun i => ((S i).1 + t.1, (S i).2 + t.2)) u = dirWidth2D n S u) ∧
    (dirWidth2D n (fun i => (c * (S i).1, c * (S i).2)) u = c * dirWidth2D n S u) ∧
    (maxFin n (fun i => maxFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) -
     minFin n (fun i => minFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) =
     dirWidth2D n S u + dirWidth2D m T u) := by
  have hnn : 0 ≤ dirWidth2D n S u := by
    unfold dirWidth2D
    have h1 := minFin_le n (fun i => (S i).1 * u.1 + (S i).2 * u.2) ⟨0, Nat.zero_lt_succ n⟩
    have h2 := le_maxFin n (fun i => (S i).1 * u.1 + (S i).2 * u.2) ⟨0, Nat.zero_lt_succ n⟩
    omega
  have htr : dirWidth2D n (fun i => ((S i).1 + t.1, (S i).2 + t.2)) u = dirWidth2D n S u := by
    unfold dirWidth2D
    have hproj : (fun i => ((S i).1 + t.1) * u.1 + ((S i).2 + t.2) * u.2) =
                 (fun i => ((S i).1 * u.1 + (S i).2 * u.2) + (t.1 * u.1 + t.2 * u.2)) := by
      funext i; grind
    rw [hproj, maxFin_add_const, minFin_add_const]
    omega
  have hsc : dirWidth2D n (fun i => (c * (S i).1, c * (S i).2)) u = c * dirWidth2D n S u := by
    unfold dirWidth2D
    have hproj : (fun i => (c * (S i).1) * u.1 + (c * (S i).2) * u.2) =
                 (fun i => c * ((S i).1 * u.1 + (S i).2 * u.2)) := by
      funext i; grind
    rw [hproj, maxFin_mul_nonneg n _ c hc, minFin_mul_nonneg n _ c hc]
    grind
  have hmink :
      maxFin n (fun i => maxFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) -
      minFin n (fun i => minFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) =
      dirWidth2D n S u + dirWidth2D m T u := by
    unfold dirWidth2D
    have hmax_inner : ∀ i,
        maxFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2) =
        maxFin m (fun j => (T j).1 * u.1 + (T j).2 * u.2) + ((S i).1 * u.1 + (S i).2 * u.2) := by
      intro i
      have hp : (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2) =
                (fun j => ((T j).1 * u.1 + (T j).2 * u.2) + ((S i).1 * u.1 + (S i).2 * u.2)) := by
        funext j; grind
      rw [hp, maxFin_add_const]
    have hmin_inner : ∀ i,
        minFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2) =
        minFin m (fun j => (T j).1 * u.1 + (T j).2 * u.2) + ((S i).1 * u.1 + (S i).2 * u.2) := by
      intro i
      have hp : (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2) =
                (fun j => ((T j).1 * u.1 + (T j).2 * u.2) + ((S i).1 * u.1 + (S i).2 * u.2)) := by
        funext j; grind
      rw [hp, minFin_add_const]
    have hmax_all :
        maxFin n (fun i => maxFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) =
        maxFin n (fun i => (S i).1 * u.1 + (S i).2 * u.2) + maxFin m (fun j => (T j).1 * u.1 + (T j).2 * u.2) := by
      have hf : (fun i => maxFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) =
                (fun i => ((S i).1 * u.1 + (S i).2 * u.2) + maxFin m (fun j => (T j).1 * u.1 + (T j).2 * u.2)) := by
        funext i; rw [hmax_inner i]; omega
      rw [hf, maxFin_add_const]
    have hmin_all :
        minFin n (fun i => minFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) =
        minFin n (fun i => (S i).1 * u.1 + (S i).2 * u.2) + minFin m (fun j => (T j).1 * u.1 + (T j).2 * u.2) := by
      have hf : (fun i => minFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) =
                (fun i => ((S i).1 * u.1 + (S i).2 * u.2) + minFin m (fun j => (T j).1 * u.1 + (T j).2 * u.2)) := by
        funext i; rw [hmin_inner i]; omega
      rw [hf, minFin_add_const]
    rw [hmax_all, hmin_all]; omega
  exact ⟨hnn, htr, hsc, hmink⟩
