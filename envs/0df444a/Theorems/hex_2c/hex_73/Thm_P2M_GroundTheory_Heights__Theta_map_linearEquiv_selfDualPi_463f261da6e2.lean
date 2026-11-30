-- Prove2me | Theorems.hex_2c.hex_73.Thm_P2M_GroundTheory_Heights__Theta_map_linearEquiv_selfDualPi_463f261da6e2
-- name    : P2M_GroundTheory_Heights__Theta_map_linearEquiv_selfDualPi_463f261da6e2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:48:51.578129+00:00
-- url     : https://prove2.me/theorems/2c73869b-48ee-53d7-b494-945419e854d8
-- title:
--   P2 M Ground Theory Heights  Theta map linear Equiv self Dual Pi 463f261da6e2: P2 M Ground Theory Heights  Theta map linear Equiv self Dual Pi 463f261da6e2
-- statement:
--   The P2 M Ground Theory Heights  Theta map linear Equiv self Dual Pi 463f261da6e2 construction uses the P2 M Ground Theory Heights  Theta map linear Equiv self Dual Pi 463f261da6e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilNonarchProps.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilNonarchProps.lean#L29-L40

import Mathlib
import Definitions.hex_23.hex_a3.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarch
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise ComplexConjugate
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F Circle}

theorem P2M_GroundTheory_Heights__Theta_map_linearEquiv_selfDualPi_463f261da6e2 (L : (ι → F) ≃ₗ[F] (ι → F)) :
    Measure.map L (selfDualPi ι ψ) =
      ((modulus (LinearEquiv.det L : F))⁻¹ : ℝ≥0) • selfDualPi ι ψ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«map_linearEquiv_selfDualPi» := P2M_GroundTheory_Heights__Theta_map_linearEquiv_selfDualPi_463f261da6e2
