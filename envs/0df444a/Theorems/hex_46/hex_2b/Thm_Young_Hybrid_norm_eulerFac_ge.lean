-- Prove2me | Theorems.hex_46.hex_2b.Thm_Young_Hybrid_norm_eulerFac_ge
-- name    : Young.Hybrid.norm_eulerFac_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:25:44.916305+00:00
-- url     : https://prove2.me/theorems/462ba424-62de-5445-8892-5c578ac0eaf4
-- title:
--   Lemma norm_eulerFac_ge (module DualExpand)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_eulerFac_ge {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {w : ℂ} (hw : 1 ≤ w.re) :
--       (1 / 2 : ℝ) ^ #M.primeFactors ≤ ‖eulerFac M χs w‖
--   ```
--
--   It is used in the proofs of `Young.Hybrid.norm_H0_le_one`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualExpand`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualExpand.lean#L39-L57

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_eulerFac_ge {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {w : ℂ} (hw : 1 ≤ w.re) :
    (1 / 2 : ℝ) ^ #M.primeFactors ≤ ‖eulerFac M χs w‖ := by sorry
