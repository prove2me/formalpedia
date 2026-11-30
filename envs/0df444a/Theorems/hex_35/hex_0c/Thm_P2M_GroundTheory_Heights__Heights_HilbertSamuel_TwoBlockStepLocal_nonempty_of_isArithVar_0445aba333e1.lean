-- Prove2me | Theorems.hex_35.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepLocal_nonempty_of_isArithVar_0445aba333e1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepLocal_nonempty_of_isArithVar_0445aba333e1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:51.692139+00:00
-- url     : https://prove2.me/theorems/350c662a-8428-4d55-b457-e40154c0ed58
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Local nonempty of is Arith Var 0445aba333e1: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Local nonempty of is Ar
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Local nonempty of is Arith Var 0445aba333e1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Local nonempty of is Arith Var 0445aba333e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepLocal.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepLocal.lean#L16-L28

import Mathlib
import Definitions.hex_6a.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepLocal
import Definitions.hex_48.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceCycle
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_2b.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCycleExpand
import Definitions.hex_3c.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockStepLocal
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepLocal

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepLocal_nonempty_of_isArithVar_0445aba333e1 {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {x : Ix κ → Ω}
    (hX : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1)) : Nonempty κ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockStepLocal».«nonempty_of_isArithVar» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepLocal_nonempty_of_isArithVar_0445aba333e1
