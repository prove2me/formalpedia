-- Prove2me | Theorems.hex_19.hex_ac.Thm_GlobalTheory_T_real_independent_skew_matrices
-- name    : GlobalTheory.T.real_independent_skew_matrices
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:32:05.06477+00:00
-- url     : https://prove2.me/theorems/19aca400-e31d-412a-ae9b-64f7526e4268
-- title:
--   T: real independent skew matrices
-- statement:
--   The T construction uses the real independent skew matrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealIndependentSkewMatricesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealIndependentSkewMatricesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatrices
import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.real_independent_skew_matrices : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ} (G : Matrix (Fin r) (Fin r) E), G.det ≠ 0 → ∀ e : Fin n → Matrix (Fin r) (Fin r) E, (∀ i, (e i)ᵀ * G + G * (e i).map cc = 0) → LinearIndependent (maximalRealSubfield E) e → LinearIndependent E e := by sorry
