-- Prove2me | Theorems.hex_0b.hex_7f.Thm_FiniteEnergyPlane_exists_halfDisk_coordinate_of_mem_sphere
-- name    : FiniteEnergyPlane.exists_halfDisk_coordinate_of_mem_sphere
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:28:59.875044+00:00
-- url     : https://prove2.me/theorems/0b7f07f7-eb70-5b82-b136-5dac492e278a
-- title:
--   Holomorphic half-disk coordinates at a boundary point of the unit disk
-- statement:
--   Let $H=\{w\in\mathbb{C}:|w|<1,\ \operatorname{Im}w\ge0\}$, $z_0\in\mathbb{C}$ with $|z_0|=1$, and $\delta>0$. There are maps $g,h:\mathbb{C}\to\mathbb{C}$ and constants $C$, $r>0$ such that:
--
--   * $g$ is smooth on $H$ and complex differentiable at every $w\in H$, with $\|Dg(w)\|\le C$, $|g(w)|\le1$ and $|g(w)-z_0|<\delta$;
--   * $|g(w)|<1$ if $w\in H$ and $\operatorname{Im}w>0$, and $|g(w)|=1$ if $w\in H$ is real;
--   * $h$ is smooth on $\{|z-z_0|<2r\}$, and for $|z|\le1$ with $|z-z_0|<r$ one has $|h(z)|\le\tfrac12$, $\operatorname{Im}h(z)\ge0$ and $g(h(z))=z$.
--
--   Role: reduces local questions at the boundary of the unit disk to the half-disk, with neighbourhoods of $z_0$ as small as desired.
--
--   **Formalization Note** The norm of $Dg$ is that of the real derivative `fderiv ℝ g w`; smoothness is `ContDiffOn ℝ ∞`.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Half-disk coordinates at a boundary point of the closed unit disk. For `|z₀| = 1` and `δ > 0` there is a map
`g`, holomorphic at every point of `H = {|w| < 1, Im w ≥ 0}`, with bounded derivative on `H`, mapping `H` into the
`δ`-neighbourhood of `z₀` in the closed unit disk, its interior into the open disk and its real points into the unit
circle, and a right inverse `h` of `g`, smooth near `z₀`, that maps the points of the closed unit disk near `z₀` into
`{|w| ≤ 1/2, Im w ≥ 0}`. -/
theorem exists_halfDisk_coordinate_of_mem_sphere (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ (g h : ℂ → ℂ) (C r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ g {w : ℂ | ‖w‖ < 1 ∧ 0 ≤ w.im} ∧
      (∀ w : ℂ, ‖w‖ < 1 → 0 ≤ w.im → DifferentiableAt ℂ g w ∧ ‖fderiv ℝ g w‖ ≤ C ∧
        g w ∈ closedBall (0 : ℂ) 1 ∧ ‖g w - z₀‖ < δ) ∧
      (∀ w : ℂ, ‖w‖ < 1 → 0 < w.im → g w ∈ ball (0 : ℂ) 1) ∧
      (∀ w : ℂ, ‖w‖ < 1 → w.im = 0 → g w ∈ sphere (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ h (ball z₀ (2 * r)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - z₀‖ < r → ‖h z‖ ≤ 1 / 2 ∧ 0 ≤ (h z).im ∧ g (h z) = z := by
  sorry

end FiniteEnergyPlane
