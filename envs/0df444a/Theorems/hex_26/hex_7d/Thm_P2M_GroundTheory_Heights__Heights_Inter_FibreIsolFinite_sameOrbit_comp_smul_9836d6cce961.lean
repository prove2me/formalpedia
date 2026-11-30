-- Prove2me | Theorems.hex_26.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_sameOrbit_comp_smul_9836d6cce961
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_sameOrbit_comp_smul_9836d6cce961
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:06:38.265968+00:00
-- url     : https://prove2.me/theorems/267dd916-b50c-585d-bf30-a1d4c82f2b5e
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite same Orbit comp smul 9836d6cce961: P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite same Orbit comp smul 9836d6cce961
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite same Orbit comp smul 9836d6cce961 construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite same Orbit comp smul 9836d6cce961 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreIsolFinite.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreIsolFinite.lean#L49-L57

import Mathlib
import Definitions.hex_94.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreIsolFinite
import Definitions.hex_68.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVanishNearPoint
import Definitions.hex_8e.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteMapOpen
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_23.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreIsolFinite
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.Inter.FibreIsolFinite
variable {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_sameOrbit_comp_smul_9836d6cce961 {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}
    (hvb : ∀ p, (v p).1 = κ p.1) {z' : (Σ k', ι' k') → ℂ} {u : (Σ k, ι k) → ℂ}
    (h : SameOrbit (fun p => z' (v p)) u) (c : K' → ℂ) (hc : ∀ k', c k' ≠ 0) :
    SameOrbit (fun p => c (v p).1 * z' (v p)) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreIsolFinite».«sameOrbit_comp_smul» := P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_sameOrbit_comp_smul_9836d6cce961
