-- Prove2me | Theorems.hex_0b.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_linO_injective_b51591c58d8e
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_linO_injective_b51591c58d8e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:43:36.270651+00:00
-- url     : https://prove2.me/theorems/0be9ca8f-5285-428f-8d56-e1b895f2c6a1
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume lin O injective b51591c58d8e: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume lin
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume lin O injective b51591c58d8e construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume lin O injective b51591c58d8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L512-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L512-L515

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_linO_injective_b51591c58d8e (γ : GL (Fin N) E) : Function.Injective (linO γ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«FiniteCovolume».«linO_injective» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_linO_injective_b51591c58d8e
