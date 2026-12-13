-- Prove2me | Theorems.hex_37.hex_0e.Thm_Erdos910_Rudin_Plane_exists_block_strip
-- name    : Erdos910.Rudin.Plane.exists_block_strip
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:50.328808+00:00
-- url     : https://prove2.me/theorems/370e54f4-e663-5da7-8d3b-26ded59e5120
-- title:
--   A block of a strip with prescribed ends and heights
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). A *block* of a section $U$ is a section built from a sub-block $L_{i'}, \dots, L_{j'}$ of the links $L_i, \dots, L_j$ of $U$ in the same chain (`IsBlock`, Rudin 1.4 (c)). Let $U$ be a section, $y_0 \in H_U$, $i < x_1 < x_2 < j + 1$ and $\varepsilon > 0$. Then there is a section $W$, numbers $u, v$ within $\varepsilon$ of $x_1, x_2$ (in some order) and a continuous $g$ with $y_0 \in g(H_W) \subseteq H_U \cap (y_0 - \varepsilon, y_0 + \varepsilon)$, such that for every $K \subseteq H_W$
--   $$\varphi_W\big((i_W, j_W + 1) \times K\big) = \varphi_U\big((\min(u,v), \max(u,v)) \times g(K)\big),$$
--   the ends of $W$ are $\varphi_U(\{u\} \times g(\cdot))$ and $\varphi_U(\{v\} \times g(\cdot))$, and $W$ is a block of a strip of $U$.
--
--   _Role:_ produces small sections around a point of $U$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/BlockSec.lean#L95-L212

import Mathlib
import Definitions.hex_19.hex_e1.Def_Rudin_Continuum_BlockSec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_block_strip (U : Section Q) {y₀ : ℝ} (hy₀ : y₀ ∈ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < U.j + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Section Q) (u v : ℝ) (g : ℝ → ℝ),
      ((|u - x₁| < ε ∧ |v - x₂| < ε) ∨ (|u - x₂| < ε ∧ |v - x₁| < ε)) ∧
      Continuous g ∧ y₀ ∈ g '' heights W ∧ g '' heights W ⊆ heights U ∩ Ioo (y₀ - ε) (y₀ + ε) ∧
      (∀ K ⊆ heights W, (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ K) =
        (stage U.k).φ '' (Ioo (min u v) (max u v) ×ˢ (g '' K))) ∧
      (∀ t ∈ heights W, (stage W.k).φ ((W.i : ℝ), t) = (stage U.k).φ (u, g t) ∧
        (stage W.k).φ ((W.j : ℝ) + 1, t) = (stage U.k).φ (v, g t)) ∧
      ∃ Z : Section Q, Z.IsStrip U ∧ W.IsBlock Z := by sorry
