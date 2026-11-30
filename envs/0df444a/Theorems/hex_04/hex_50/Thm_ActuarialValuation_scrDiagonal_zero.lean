-- Prove2me | Theorems.hex_04.hex_50.Thm_ActuarialValuation_scrDiagonal_zero
-- name    : ActuarialValuation.scrDiagonal_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:12:26.613543+00:00
-- url     : https://prove2.me/theorems/04507909-047b-45ba-9f4f-f4da42c25164
-- title:
--   Two-module capital charges and correlation cross terms: scrDiagonal_zero
-- statement:
--   Zero standalone capital has zero diagonal contribution. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   Q(0)=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. European Union (2009), Solvency II Directive 2009/138/EC, Article 104 and Annex IV, https://eur-lex.europa.eu/legal-content/EN/TXT/?uri=CELEX:32009L0138; Bank of England Prudential Regulation Authority (2024), Standard Formula Annexes, https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf. Parent topic: Correlation-based insurance capital aggregation, systematic cross terms, quadratic risk charges and diversification benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.bankofengland.co.uk/-/media/boe/files/prudential-regulation/policy-statement/2024/november/ps1524app7.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_dc.hex_79.Def_actuarial_scrDiagonal

namespace ActuarialValuation

theorem scrDiagonal_zero  : scrDiagonal 0 = 0 := by sorry

end ActuarialValuation
