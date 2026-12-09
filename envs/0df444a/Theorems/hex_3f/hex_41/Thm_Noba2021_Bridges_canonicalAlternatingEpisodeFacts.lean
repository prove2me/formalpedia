-- Prove2me | Theorems.hex_3f.hex_41.Thm_Noba2021_Bridges_canonicalAlternatingEpisodeFacts
-- name    : Noba2021.Bridges.canonicalAlternatingEpisodeFacts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:10:24.853989+00:00
-- url     : https://prove2.me/theorems/3f418c52-f717-5e74-a5fe-dd4ca3d3069a
-- title:
--   Chronological episodes of the actual doubly reflected Lévy path
-- statement:
--   Initial first contact and the two restarted path identities give exact alternating cap and zero contacts by induction, including infinite clocks and no inactive-regulator atoms.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_01.hex_a2.Thm_Noba2021_Bridges_initialUpperContact
import Theorems.hex_62.hex_3a.Thm_Noba2021_Bridges_upperLegActualComplete
import Theorems.hex_4e.hex_c6.Thm_Noba2021_Bridges_lowerLegActualComplete
import Theorems.hex_98.hex_b0.Thm_Noba2021_Bridges_chronologicalEpisodeClockArithmetic
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.canonicalAlternatingEpisodeFacts (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (x a : ℝ) (ha : 0 < a) (L R : StieltjesFunction ℝ)
    (U D : ℕ → WithTop ℝ≥0) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    let V (t : ℝ≥0) := Y t-L t+R t
    let X (s t : ℝ≥0) := p (s+t)-p s
    let δ (g : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup g t-g t) a ()
    let f (t : ℝ≥0) := max x (LevyExtrema.SBA.runSup (fun u => -p u) t)+p t
    PathHyp Y a →
    (∀ t<0, L t=0) → (∀ t<0, R t=0) →
    (∀ t, Y t-L t+R t ∈ Icc 0 a) →
    L.measure {t | Y t-L t+R t<a}=0 →
    R.measure {t | 0<Y t-L t+R t}=0 →
    U 0=firstAbove (fun t (_ : Unit) => f t) a () →
    (∀ n, U n=⊤ → D n=⊤) → (∀ n, D n=⊤ → U (n+1)=⊤) →
    (∀ (n : ℕ) (s : ℝ≥0), U n=(s:WithTop ℝ≥0) → D n=(s:WithTop ℝ≥0)+δ (X s)) →
    (∀ (n : ℕ) (s : ℝ≥0), D n=(s:WithTop ℝ≥0) → U (n+1)=(s:WithTop ℝ≥0)+δ (fun t => -X s t)) →
    (∀ (n : ℕ) (s : ℝ≥0), U n=(s:WithTop ℝ≥0) →
      V s=a ∧ R s=leftLim R (s:ℝ) ∧
      ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<D n → R t=R s) ∧
    (∀ (n : ℕ) (s : ℝ≥0), D n=(s:WithTop ℝ≥0) →
      V s=0 ∧ L s=leftLim L (s:ℝ) ∧
      ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<U (n+1) → L t=L s) := by sorry
