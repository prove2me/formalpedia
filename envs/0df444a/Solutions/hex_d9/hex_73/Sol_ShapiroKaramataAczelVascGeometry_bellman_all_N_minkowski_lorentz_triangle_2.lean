-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.bellman_all_N_minkowski_lorentz_triangle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:05:09.29228+00:00
-- url     : https://prove2.me/submissions/24132059-820c-461b-89de-bf36cc382ab2

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_42.hex_de.Thm_ShapiroKaramataAczelVascGeometry_aczel_all_N_lorentzian_cone_sos
import Theorems.hex_16.hex_76.Thm_ShapiroKaramataAczelVascGeometry_aczel_all_N_uncancelled_direct_bound

open ShapiroKaramataAczelVascGeometry

theorem solution (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha0 : 0 ≤ a₀) (hb0 : 0 ≤ b₀)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2)
    (hb_cone : sum1 (fun i => b i ^ 2) N ≤ b₀ ^ 2) :
    let Qa := a₀ ^ 2 - sum1 (fun i => a i ^ 2) N;
    let Qb := b₀ ^ 2 - sum1 (fun i => b i ^ 2) N;
    let Qab := (a₀ + b₀) ^ 2 - sum1 (fun i => (a i + b i) ^ 2) N;
    let Bab := a₀ * b₀ - sum1 (fun i => a i * b i) N;
    Qab - Qa - Qb = 2 * Bab ∧
    0 ≤ Qab - Qa - Qb ∧
    4 * Qa * Qb ≤ (Qab - Qa - Qb) ^ 2 := by
  dsimp only
  have hsum_sq : ∀ m : Nat,
      sum1 (fun i => (a i + b i) ^ 2) m
        = sum1 (fun i => a i ^ 2) m + 2 * sum1 (fun i => a i * b i) m + sum1 (fun i => b i ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, sum1, ihr]; grind
  have hid : ((a₀ + b₀) ^ 2 - sum1 (fun i => (a i + b i) ^ 2) N)
        - (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) - (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
      = 2 * (a₀ * b₀ - sum1 (fun i => a i * b i) N) := by
    rw [hsum_sq N]; grind
  have hsign := (aczel_all_N_lorentzian_cone_sos a b a₀ b₀ N ha_cone).2.2 ha0 hb0 hb_cone
  have hacz := aczel_all_N_uncancelled_direct_bound a b a₀ b₀ N ha_cone
  have hsq4 : (2 * (a₀ * b₀ - sum1 (fun i => a i * b i) N)) ^ 2
      = 4 * (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2 := by grind
  refine ⟨hid, by omega, ?_⟩
  rw [hid, hsq4]
  have h4 : 4 * (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
      = 4 * ((a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)) := by grind
  omega
