-- Prove2me | Theorems.hex_3f.hex_5f.Thm_Young_Hybrid_kPart_mul_kCompl
-- name    : Young.Hybrid.kPart_mul_kCompl
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:18.165924+00:00
-- url     : https://prove2.me/theorems/3f5ff2ce-12b5-515e-b1e7-18cb267bf15a
-- title:
--   Lemma kPart_mul_kCompl (module ConductorSplit)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem kPart_mul_kCompl {q : ℕ} (hq : q ≠ 0) (k : ℕ) : kPart q k * kCompl q k = q
--   ```
--
--   It is used in the proofs of `Young.Hybrid.kCompl_dvd`, `Young.Hybrid.kCompl_mul_eq`, `Young.Hybrid.kCompl_ne_zero`, `Young.Hybrid.kPart_mul_eq`, `Young.Hybrid.kPart_mul_mul_kCompl`, `Young.Hybrid.sum_moduli_eq_tsum`, `Young.Hybrid.sum_r_eq_tsum`, `Young.Hybrid.totient_split`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ConductorSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ConductorSplit.lean#L32-L36

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.kPart_mul_kCompl {q : ℕ} (hq : q ≠ 0) (k : ℕ) : kPart q k * kCompl q k = q := by sorry
