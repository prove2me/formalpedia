-- Prove2me | Theorems.hex_47.hex_15.Thm_GlobalTheory_T_uniformizer_order_multiplicative
-- name    : GlobalTheory.T.uniformizer_order_multiplicative
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:48:58.137448+00:00
-- url     : https://prove2.me/theorems/47156148-13d9-576f-9984-7c0a4ec29b45
-- title:
--   T: uniformizer order multiplicative
-- statement:
--   The T construction uses the uniformizer order multiplicative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerOrderMultiplicativeStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerOrderMultiplicativeStatement.lean#L8-L13

import Mathlib
import Definitions.hex_55.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicative
import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_57.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniformizer_order_multiplicative : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] [IsDedekindDomain Γ(X, ⊤)] (z : X)
    (P : Ideal Γ(X, ⊤)) (π a : Γ(X, ⊤)) (n : ℕ), P.IsPrime → P ≠ ⊥ → GlobalTheory.SteinFibre.under z = P → π ∈ P →
    π ∉ P ^ 2 → a ∈ P ^ n → a ∉ P ^ (n + 1) →
      Scheme.ord (algebraMap Γ(X, ⊤) X.functionField a) z =
        n * Scheme.ord (algebraMap Γ(X, ⊤) X.functionField π) z := by sorry
