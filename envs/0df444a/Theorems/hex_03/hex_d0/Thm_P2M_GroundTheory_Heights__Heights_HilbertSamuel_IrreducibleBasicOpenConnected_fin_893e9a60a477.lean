-- Prove2me | Theorems.hex_03.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IrreducibleBasicOpenConnected_fin_893e9a60a477
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IrreducibleBasicOpenConnected_fin_893e9a60a477
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:53.193756+00:00
-- url     : https://prove2.me/theorems/03d0786d-76f0-58c4-84da-45a9fa11299a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Irreducible Basic Open Connected fin 893e9a60a477: P2 M Ground Theory Heights  Heights Hilbert Samuel Irreducible Basic Open Connected fin 893e9a60a4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Irreducible Basic Open Connected fin 893e9a60a477 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Irreducible Basic Open Connected fin 893e9a60a477 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IrreducibleConnected/PIrreducibleBasicOpenConnected.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IrreducibleConnected/PIrreducibleBasicOpenConnected.lean#L12-L24

import Mathlib
import Definitions.hex_0c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_StatementsBasicOpen
import Definitions.hex_88.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_StatementsUnbranched
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_BasicOpenSteps
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_c2.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_PIrreducibleBasicOpenConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IrreducibleBasicOpenConnected_fin_893e9a60a477 (hU : UnbranchedPartConnected.Statement) (n : ℕ)
    (W : Ideal (MvPolynomial (Fin n) ℂ)) (g : MvPolynomial (Fin n) ℂ) (hW : W.IsPrime) (hg : g ∉ W) :
    IsPreconnected (ComplexSets.zeroSet W \ {x : Fin n → ℂ | eval x g = 0}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IrreducibleBasicOpenConnected».«fin» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IrreducibleBasicOpenConnected_fin_893e9a60a477
