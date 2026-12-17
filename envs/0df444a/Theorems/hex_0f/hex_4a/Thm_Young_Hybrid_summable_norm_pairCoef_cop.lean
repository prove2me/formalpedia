-- Prove2me | Theorems.hex_0f.hex_4a.Thm_Young_Hybrid_summable_norm_pairCoef_cop
-- name    : Young.Hybrid.summable_norm_pairCoef_cop
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:15.77932+00:00
-- url     : https://prove2.me/theorems/0f4a5f95-28d6-59c4-bd15-c477644f354c
-- title:
--   Lemma summable_norm_pairCoef_cop (module DualSum)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem summable_norm_pairCoef_cop {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) {w : ℂ}
--       (hw : 1 < w.re) :
--       Summable fun c : CopPair ↦ ‖pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w)‖
--   ```
--
--   It is used in the proofs of `Young.Hybrid.dual_expand`, `Young.Hybrid.summable_pairCoef_dualW`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualSum`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualSum.lean#L108-L120

import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex
open Young
open Young.Hybrid

theorem Young.Hybrid.summable_norm_pairCoef_cop {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) {w : ℂ}
    (hw : 1 < w.re) :
    Summable fun c : CopPair ↦ ‖pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w)‖ := by sorry
