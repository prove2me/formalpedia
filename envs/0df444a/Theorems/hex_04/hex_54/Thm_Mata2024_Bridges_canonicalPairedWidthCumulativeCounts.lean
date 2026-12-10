-- Prove2me | Theorems.hex_04.hex_54.Thm_Mata2024_Bridges_canonicalPairedWidthCumulativeCounts
-- name    : Mata2024.Bridges.canonicalPairedWidthCumulativeCounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:33:14.067802+00:00
-- url     : https://prove2.me/theorems/0454d2a1-8cc6-53ec-a33c-fa93addec64f
-- title:
--   canonicalPairedWidthCumulativeCounts
-- statement:
--   Bound the two cumulative regulator differences by alternating counts for the narrow and wide reflections.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_cb.hex_fd.Thm_Noba2021_Bridges_stieltjesDifferenceFromNonnegativeIncrement
import Theorems.hex_96.hex_26.Thm_Noba2021_Bridges_wideEpisodeCashCountLower
import Theorems.hex_ba.hex_bf.Thm_Noba2021_Bridges_narrowEpisodeCashCountUpper
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalPairedWidthCumulativeCounts (Y : ℝ → ℝ) (a b q : ℝ) (ha : 0<a) (hab : a<b) (hq : 0<q)
    (L R U V : StieltjesFunction ℝ)
    (hnL : ∀ t<0,L t=0) (hnR : ∀ t<0,R t=0)
    (hwL : ∀ t<0,U t=0) (hwR : ∀ t<0,V t=0)
    (hL0 : 0 ≤ L 0-U 0) (hR0 : 0 ≤ R 0-V 0)
    (hLm : Monotone (fun u : ℝ≥0 => L u-U u))
    (hRm : Monotone (fun u : ℝ≥0 => R u-V u))
    (A B C D : ℕ → WithTop ℝ≥0)
    (hAB : ∀ n, A n ≤ B n ∧ B n ≤ A (n+1)) (hCD : ∀ n, C n ≤ D n ∧ D n ≤ C (n+1))
    (hFA : ∀ t : ℝ≥0, ∃ n, (t:WithTop ℝ≥0)<A n)
    (hFC : ∀ t : ℝ≥0, ∃ n, (t:WithTop ℝ≥0)<C n) :
    let S (t : ℝ≥0) := Y t-L t+R t
    let T (t : ℝ≥0) := Y t-U t+V t
    (∀ t, S t∈Icc 0 a ∧ T t∈Icc 0 b ∧ T t-S t∈Icc 0 (b-a)) →
    (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<A 0 → L t=U t ∧ R t=V t) →
    (∀ (n : ℕ) (s : ℝ≥0), A n=(s:WithTop ℝ≥0) → S s=a ∧ R s=leftLim R (s:ℝ) ∧
        ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<B n → R t=R s) →
    (∀ (n : ℕ) (s : ℝ≥0), B n=(s:WithTop ℝ≥0) → S s=0 ∧ L s=leftLim L (s:ℝ) ∧
        ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<A (n+1) → L t=L s) →
    (∀ (n : ℕ) (s : ℝ≥0), C n=(s:WithTop ℝ≥0) → T s=b) →
    (∀ (n : ℕ) (s : ℝ≥0), D n=(s:WithTop ℝ≥0) → T s=0) →
    let dL (t : ℝ≥0) := (L t-U t)/(b-a)
    let dR (t : ℝ≥0) := (R t-V t)/(b-a)
    ∀ t : ℝ≥0,
      ((∑' n, if C n ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (dL t) ∧
        ENNReal.ofReal (dL t) ≤ ∑' n, if A n ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ∧
      ((∑' n, if D n ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (dR t) ∧
        ENNReal.ofReal (dR t) ≤ ∑' n, if B n ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) := by sorry
