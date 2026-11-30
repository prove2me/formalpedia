-- Prove2me | Theorems.hex_0e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_orbitSet_hyps_f5ab145f681a
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_orbitSet_hyps_f5ab145f681a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:43:01.339221+00:00
-- url     : https://prove2.me/theorems/0e4703cb-725f-552f-b40c-059815434479
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume orbit Set hyps f5ab145f681a: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume orbit
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume orbit Set hyps f5ab145f681a construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume orbit Set hyps f5ab145f681a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L546-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L546-L563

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_orbitSet_hyps_f5ab145f681a (V : HermSpace E N) (L : Submodule (𝓞 E) (Fin N → E)) (v : Fin N → E)
    (hv : v ∈ L) (hv0 : v ≠ 0) (hvv : V.h v v = 0) :
    v ∈ orbitSet V L v ∧ orbitSet V L v ⊆ L ∧ (∀ u ∈ orbitSet V L v, u ≠ 0 ∧ V.h u u = 0) ∧
    (∀ g : unitaryGroup V, g ∈ stab V L → ∀ u ∈ orbitSet V L v,
      ((g : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ u ∈ orbitSet V L v) ∧
    (∃ C : ℕ, ∀ u ∈ orbitSet V L v, lineIndex L u ≤ C) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«FiniteCovolume».«orbitSet_hyps» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_orbitSet_hyps_f5ab145f681a
