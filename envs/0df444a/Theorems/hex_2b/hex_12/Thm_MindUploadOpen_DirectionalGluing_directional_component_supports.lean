-- Prove2me | Theorems.hex_2b.hex_12.Thm_MindUploadOpen_DirectionalGluing_directional_component_supports
-- name    : MindUploadOpen.DirectionalGluing.directional_component_supports
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T09:53:47.119831+00:00
-- url     : https://prove2.me/theorems/2b125ff6-2885-5498-a524-55ba9e24cb4e
-- title:
--   Theorem 1.5 — A fixed-point support in a directional cycle meets every part (directional_component_supports)
-- statement:
--   Consider a nondegenerate admissible CTLN with uniform positive input, a simply embedded partition, and a directional cycle. The intersection of any global fixed-point support with each part is a fixed-point support of the subcircuit on that part.
-- source:
--   Caitlyn Parmelee, Juliana Londono Alvarez, Carina Curto, Katherine Morrison, Sequential Attractors in Combinatorial Threshold-Linear Networks, arXiv:2107.10244v4 (2022-08-15), https://arxiv.org/html/2107.10244v4 ; SIAM Journal on Applied Dynamical Systems 21(2), 1597-1630, 2022, doi:10.1137/21M1445120. Theorem 1.5, the already proved forward implication. Since each part is nonempty and theta is positive, its fixed-point support cannot be empty.

import Definitions.hex_0f.hex_66.Def_MOP_DirectionalGluing

open MindUploadOpen.CTLNGrowth
open MindUploadOpen.DirectionalGluing

theorem MindUploadOpen.DirectionalGluing.directional_component_supports
    (n N : ℕ) (B : NonEdgeMatrix n) (hB : ∀ i, B i i = false)
    (ε δ θ : ℝ) (hlegal : Legal ε δ) (hθ : 0 < θ)
    (hnd : Nondegenerate (systemMatrix B ε δ))
    (P : Fin (N + 1) → Finset (Fin n))
    (hcycle : DirectionalCycle B P) (hsimple : SimplyEmbedded B P)
    (σ : Finset (Fin n)) (hσ : FixedSupportIn B ε δ θ Finset.univ σ) :
    ∀ i, FixedSupportIn B ε δ θ (P i) (σ ∩ P i) := by
  sorry
