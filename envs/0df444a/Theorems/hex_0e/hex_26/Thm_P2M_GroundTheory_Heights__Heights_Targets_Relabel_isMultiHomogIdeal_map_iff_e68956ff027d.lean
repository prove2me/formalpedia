-- Prove2me | Theorems.hex_0e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_isMultiHomogIdeal_map_iff_e68956ff027d
-- name    : P2M_GroundTheory_Heights__Heights_Targets_Relabel_isMultiHomogIdeal_map_iff_e68956ff027d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:41:52.576594+00:00
-- url     : https://prove2.me/theorems/0e26cc84-c0a4-47a0-ba39-93a9a9b050d0
-- title:
--   P2 M Ground Theory Heights  Heights Targets Relabel is Multi Homog Ideal map iff e68956ff027d: P2 M Ground Theory Heights  Heights Targets Relabel is Multi Homog Ideal map iff e68956ff027d
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Relabel is Multi Homog Ideal map iff e68956ff027d construction uses the P2 M Ground Theory Heights  Heights Targets Relabel is Multi Homog Ideal map iff e68956ff027d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/RelabelTransport.lean#L107-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/RelabelTransport.lean#L107-L120

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_51.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_PNefOnFibresRelabel
import Definitions.hex_5b.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_RelabelTransport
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets GroundTheory.Heights₂.Heights.Targets.Relabel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {K' : Type*} [Fintype K'] {ι' : K' → Type*} [∀ k, Fintype (ι' k)]
  (e : K ≃ K') (h : ∀ k, ι k ≃ ι' (e k))

theorem P2M_GroundTheory_Heights__Heights_Targets_Relabel_isMultiHomogIdeal_map_iff_e68956ff027d (V : Ideal (MRingOver F ι)) :
    IsMultiHomogIdeal (V.map (ringEquiv F e h)) ↔ IsMultiHomogIdeal V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«Relabel».«isMultiHomogIdeal_map_iff» := P2M_GroundTheory_Heights__Heights_Targets_Relabel_isMultiHomogIdeal_map_iff_e68956ff027d
