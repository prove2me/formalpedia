-- Prove2me | Theorems.hex_2b.hex_28.Thm_Erdos910_Rudin_Plane_TT_star
-- name    : Erdos910.Rudin.Plane.TT_star
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:40.597947+00:00
-- url     : https://prove2.me/theorems/2b28643a-8276-5c1c-8966-530ab2095c44
-- title:
--   T shrinks away from separators missing B
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). In the proof of Lemma 3, suppose the intervals $\Omega_m$ run through all rational intervals and every B-step has been carried out. If $S$ is a separator of $I$ disjoint from $B$ and $X$ a strip of $U$, then $X$ has a strip $Y$ with
--   $$Y \cap T \cap S = \emptyset.$$
--
--   _Role:_ the hypothesis of Lemma 2 for $T$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Lemma3.lean#L242-L303

import Mathlib
import Definitions.hex_01.hex_71.Def_Rudin_Continuum_Lemma3

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
set_option linter.unusedSectionVars false
variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}
variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

theorem Erdos910.Rudin.Plane.TT_star (hΩ : ∀ q₁ q₂ : ℚ, ∃ m, Ω m = ((q₁ : ℝ), (q₂ : ℝ)))
    (hTb : ∀ m k, BTask U Ω m k (f (2 * Nat.pair m k + 1 + 1)))
    {S : Set E} (hS : IsSeparator Q.I S) (hSB : Disjoint S B) {X : Section Q}
    (hX : X.IsStrip U) : ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ TT U r f ∩ S = ∅ := by sorry
