-- Prove2me | Theorems.hex_0e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_loewner_inv_2ecffa77a8a1
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_loewner_inv_2ecffa77a8a1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:52:51.162834+00:00
-- url     : https://prove2.me/theorems/0e47710e-73de-4113-a937-9bf9213b1c62
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Gram Det Sandwich loewner inv 2ecffa77a8a1: P2 M Ground Theory Heights  Heights Nine Statements Gram Det Sandwich loewner inv 2ecffa77a8a1
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Gram Det Sandwich loewner inv 2ecffa77a8a1 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Gram Det Sandwich loewner inv 2ecffa77a8a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PGramDetSandwich.lean#L11-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PGramDetSandwich.lean#L11-L46

import Mathlib
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramDetSandwich
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_loewner_inv_2ecffa77a8a1 {N : ℕ} (hN : 0 < N) (H : Matrix (Fin N) (Fin N) ℂ) (c M : ℝ)
    (hc : 0 < c) (hH : H.PosDef)
    (h1 : (H⁻¹ - (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef)
    (h2 : ((M : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H⁻¹).PosSemidef) :
    c ≤ M ∧ (H - ((M⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef ∧
      (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H).PosSemidef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«GramDetSandwich».«loewner_inv» := P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_loewner_inv_2ecffa77a8a1
