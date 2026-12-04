-- Prove2me | Theorems.hex_1b.hex_1d.Thm_GlobalTheory_PsCo_Pc3_ReproPf_star_evL
-- name    : GlobalTheory.PsCo.Pc3.ReproPf.star_evL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:11:42.612916+00:00
-- url     : https://prove2.me/theorems/1b1d9d8e-0c46-5e5f-96f7-cef2c7509d35
-- title:
--   Repro Pf: star ev L
-- statement:
--   The Repro Pf construction uses the star ev L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReproducingPolynomialValueAtOneMaxCompact.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReproducingPolynomialValueAtOneMaxCompact.lean#L48-L59

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.ReproPf
variable {n : ℕ} (ε : Fin n → Bool)

theorem GlobalTheory.PsCo.Pc3.ReproPf.star_evL (P : Poly n) : ∃ Q : Poly n, Q.totalDegree ≤ P.totalDegree ∧
    ∀ k, star (evL ε P k) = evL ε Q k := by sorry
