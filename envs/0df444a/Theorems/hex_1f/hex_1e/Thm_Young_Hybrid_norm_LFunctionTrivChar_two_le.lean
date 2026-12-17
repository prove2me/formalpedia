-- Prove2me | Theorems.hex_1f.hex_1e.Thm_Young_Hybrid_norm_LFunctionTrivChar_two_le
-- name    : Young.Hybrid.norm_LFunctionTrivChar_two_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:25:52.634676+00:00
-- url     : https://prove2.me/theorems/1f1e6cdb-2e7b-5dab-a6bd-752af3cdecb4
-- title:
--   Lemma norm_LFunctionTrivChar_two_le (module DualExpand)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_LFunctionTrivChar_two_le (M : ℕ) [NeZero M] {w : ℂ} (hw : 1 ≤ w.re) :
--       ‖DirichletCharacter.LFunctionTrivChar M (2 * w)‖ ≤ zeta2
--   ```
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualExpand`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualExpand.lean#L113-L120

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

theorem Young.Hybrid.norm_LFunctionTrivChar_two_le (M : ℕ) [NeZero M] {w : ℂ} (hw : 1 ≤ w.re) :
    ‖DirichletCharacter.LFunctionTrivChar M (2 * w)‖ ≤ zeta2 := by sorry
