-- Prove2me | Theorems.hex_2f.hex_cd.Thm_MindUploadOpen_DirectionalGluing_all_component_supports_glue_conjecture
-- name    : MindUploadOpen.DirectionalGluing.all_component_supports_glue_conjecture
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T09:53:58.707375+00:00
-- url     : https://prove2.me/theorems/2fcd3e3f-f2f3-59d1-9b1d-11cffba24bc1
-- title:
--   Conjecture 1.6 — Do local fixed-point supports compose into a global one? (all_component_supports_glue_conjecture)
-- statement:
--   Consider a nondegenerate admissible CTLN with uniform positive input, a simply embedded partition, and a directional cycle. If the intersection of a set sigma with each part is a fixed-point support of the subcircuit on that part, then sigma is a fixed-point support of the whole circuit.
-- source:
--   Caitlyn Parmelee, Juliana Londono Alvarez, Carina Curto, Katherine Morrison, Sequential Attractors in Combinatorial Threshold-Linear Networks, arXiv:2107.10244v4 (2022-08-15), https://arxiv.org/html/2107.10244v4 ; SIAM Journal on Applied Dynamical Systems 21(2), 1597-1630, 2022, doi:10.1137/21M1445120. Conjecture 1.6, the unresolved reverse implication. The forward implication is the separate known Theorem 1.5 milestone. The same graph and epsilon,delta,theta are used in all restrictions; fixed-point values need not coincide. No stability or limit-cycle claim is included.

import Definitions.hex_0f.hex_66.Def_MOP_DirectionalGluing

open MindUploadOpen.CTLNGrowth
open MindUploadOpen.DirectionalGluing

theorem MindUploadOpen.DirectionalGluing.all_component_supports_glue_conjecture
    (n N : ℕ) (B : NonEdgeMatrix n) (hB : ∀ i, B i i = false)
    (ε δ θ : ℝ) (hlegal : Legal ε δ) (hθ : 0 < θ)
    (hnd : Nondegenerate (systemMatrix B ε δ))
    (P : Fin (N + 1) → Finset (Fin n))
    (hcycle : DirectionalCycle B P) (hsimple : SimplyEmbedded B P)
    (σ : Finset (Fin n))
    (hcomponents : ∀ i, FixedSupportIn B ε δ θ (P i) (σ ∩ P i)) :
    FixedSupportIn B ε δ θ Finset.univ σ := by
  sorry
