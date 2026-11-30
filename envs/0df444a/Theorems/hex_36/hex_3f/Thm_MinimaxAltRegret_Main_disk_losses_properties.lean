-- Prove2me | Theorems.hex_36.hex_3f.Thm_MinimaxAltRegret_Main_disk_losses_properties
-- name    : MinimaxAltRegret.Main.disk_losses_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:32.931227+00:00
-- url     : https://prove2.me/theorems/363f7356-939e-5ebd-ae78-5046fd521f4d
-- title:
--   The disk losses H^(1) and H^(2) are continuous, convex and [0,1]-valued
-- statement:
--   Let $D=\{x\in\mathbb R^2:\|x\|_2\le1\}$ be the unit disk, $w=(\cos\varphi,\sin\varphi)$ a boundary point and $\delta>0$. The two losses of the disk construction,
--
--   $$H^{(1)}_w(x)=\frac{1-\langle w,x\rangle}{2},\qquad H^{(2)}_{w,\delta}(x)=\frac12\max\Bigl\{1-\frac{1-\langle w,x\rangle}{\delta},\,0\Bigr\},$$
--
--   are continuous on $\mathbb R^2$, convex on $D$, and take values in $[0,1]$ on $D$.
--
--   The first is affine and the second is a maximum of two affine functions; the range claim uses $0\le1-\langle w,x\rangle\le2$ on $D$. This shows that the environment of Lemma B.1 uses admissible continuous convex $[0,1]$-valued losses.
--
--   **Formalization Note** Epochs and rounds are zero-based: epoch $j$ of the paper is `j-1` here, so `diskDelta j` $=r^j/8$ with $r=1/4096$, and epoch $j$ occupies the rounds `diskStart j`, ..., `diskStart j + diskLen j - 1`, followed by the separator round `diskStart j + diskLen j`. Directions are encoded by angles: $w=(\cos\varphi,\sin\varphi)$ is `diskDir φ`.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 18 (PDF p. 18), Eqs. (27)-(28) and the following sentence

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_losses_properties (φ δ : ℝ) (hδ : 0 < δ) :
    Continuous (diskH1 φ) ∧ ConvexOn ℝ unitDisk (diskH1 φ) ∧
      (∀ x ∈ unitDisk, diskH1 φ x ∈ Set.Icc (0 : ℝ) 1) ∧
    Continuous (diskH2 φ δ) ∧ ConvexOn ℝ unitDisk (diskH2 φ δ) ∧
      (∀ x ∈ unitDisk, diskH2 φ δ x ∈ Set.Icc (0 : ℝ) 1) := by sorry
end MinimaxAltRegret.Main
