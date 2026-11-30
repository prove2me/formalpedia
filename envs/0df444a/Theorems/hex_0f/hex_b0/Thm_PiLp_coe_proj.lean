-- Prove2me | Theorems.hex_0f.hex_b0.Thm_PiLp_coe_proj
-- name    : PiLp.coe_proj
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:13:03.054038+00:00
-- url     : https://prove2.me/theorems/0fb0e9be-5945-44e6-afa4-c179e3272375
-- title:
--   Pi Lp: coe proj
-- statement:
--   The source theorem `PiLp.coe_proj` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/WithLp.lean#L9-L11

import Mathlib.Analysis.InnerProductSpace.PiL2



open WithLp ENNReal

theorem PiLp.coe_proj (p : ENNReal) {ι : Type*} (𝕜 : Type*) {E : ι → Type*} [Semiring 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] {i : ι} :
    ⇑(proj p (𝕜 := 𝕜) E i) = fun x ↦ x i := by sorry
