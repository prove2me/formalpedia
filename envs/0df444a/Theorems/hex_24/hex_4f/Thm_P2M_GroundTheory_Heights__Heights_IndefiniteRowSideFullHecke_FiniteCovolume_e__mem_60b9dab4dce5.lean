-- Prove2me | Theorems.hex_24.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_e__mem_60b9dab4dce5
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_e__mem_60b9dab4dce5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:47.272703+00:00
-- url     : https://prove2.me/theorems/244fec11-e77f-4c23-bcb8-a8504c7f6ceb
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume e  mem 60b9dab4dce5: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume e  mem 60b9da
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume e  mem 60b9dab4dce5 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume e  mem 60b9dab4dce5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L462-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L462-L462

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_e__mem_60b9dab4dce5 : e₀ E ∈ stdLattice E 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«FiniteCovolume».«e₀_mem» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_e__mem_60b9dab4dce5
