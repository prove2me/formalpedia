-- Prove2me | Theorems.hex_1d.hex_ea.Thm_nCT_main_twisted_theorem
-- name    : nCT.main_twisted_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:25:14.152344+00:00
-- url     : https://prove2.me/theorems/1dea964f-959b-4480-b619-5ca14ae5cffb
-- title:
--   n CT: main twisted theorem
-- statement:
--   **Theorem (Main twisted theorem).**
--
--   Let $n\ge 2$ be an integer. For every $J\in\mathbb{N}$,
--   positive real numbers $t_0<t_1<\cdots<t_J$, and every
--   $n$-tuple of real-valued Schwartz functions
--   ${\mathbf f}=(f_i)_{i\in[n)}$ satisfying
--   $$\|f_i\|_{2^{\min(n,i+2)}}=1$$
--   for $i\in[n)$, we have
--   $$\sum_{j\in[J)}\|A_{t_{j+1}}(\mathbf 1_{[0,1]},\mathbf f) -
--     A_{t_j}(\mathbf 1_{[0,1]},\mathbf f)\|_{L^2(\mathbb{R}^n)}^2
--   \le C_{\text{Main twisted theorem}}J^{1-2^{-n+2}},
--   $$
--   where
--   $C_{\text{Main twisted theorem}}=2^{666}.$
--
--   *Implementation notes:* 1. The Lean formulation of $L^p$ norms here (`MeasureTheory.eLpNorm`) uses
--   the lower Lebesgue integral, which exists regardless of measurability of the integrated function.
--   This differs from standard mathematical convention. In this theorem, this does not make
--   a difference, because the integrated function
--   $A_{t_{j+1}}(\mathbf 1_{[0,1]},\mathbf f) - A_{t_j}(\mathbf 1_{[0,1]},\mathbf f)$ is again Schwartz
--   for every $j\in [J)$, and in particular measurable with finite $L^2(\mathbb{R}^n)$ norm.
--   2. We allow $J = 0$ where the conclusion holds trivially.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Theorems.lean#L134-L140
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Theorems.lean#L134-L140

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
public import Definitions.hex_3a.hex_f0.Def_LeanNct_Theorems
set_option autoImplicit true
@[expose] public section
open nCT
public section
noncomputable section
open MeasureTheory Set ENNReal Filter
open scoped SchwartzMap Topology
variable {n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem nCT.main_twisted_theorem (hn : 2 ≤ n) {J : ℕ}
    {t : Fin (J + 1) → ℝ} (ht : ∀ i, 0 < t i) (ht' : StrictMono t)
    {f : Fin n → 𝓢(ℝ^n, ℝ)} (hf : ∀ i, eLpNorm (f i) (2 ^ min n (i + 2)) volume = 1) :
    ∑ j : Fin J, eLpNorm (𝐀 (t (j.succ))  (𝟙 (Icc 0 1)) (f ·)
      - 𝐀 (t j.castSucc) (𝟙 (Icc 0 1)) (f ·)) 2 volume ^ 2
        ≤ 2 ^ 666 * J ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2)) := by sorry
