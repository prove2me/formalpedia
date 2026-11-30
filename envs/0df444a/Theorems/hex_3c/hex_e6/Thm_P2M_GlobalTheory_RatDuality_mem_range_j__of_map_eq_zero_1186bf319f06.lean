-- Prove2me | Theorems.hex_3c.hex_e6.Thm_P2M_GlobalTheory_RatDuality_mem_range_j__of_map_eq_zero_1186bf319f06
-- name    : P2M_GlobalTheory_RatDuality_mem_range_j__of_map_eq_zero_1186bf319f06
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:06:27.411237+00:00
-- url     : https://prove2.me/theorems/3ce606cb-f0a6-51da-8b64-830e7eee738a
-- title:
--   P2 M Global Theory Rat Duality mem range j  of map eq zero 1186bf319f06: P2 M Global Theory Rat Duality mem range j  of map eq zero 1186bf319f06
-- statement:
--   The P2 M Global Theory Rat Duality mem range j  of map eq zero 1186bf319f06 construction uses the P2 M Global Theory Rat Duality mem range j  of map eq zero 1186bf319f06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalLocalDualityOfLocalTateDuality.lean#L101-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalLocalDualityOfLocalTateDuality.lean#L101-L131

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFree
import Definitions.hex_55.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDualityStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDualityStatement
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDualityStatement
import Definitions.hex_57.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLocalDualityOfLocalTateDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
noncomputable section
open GlobalTheory GlobalTheory.RatDuality
variable {O G VT VT' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
    [Group G] [TopologicalSpace G]
    [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul O VT]
    [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul O VT']

theorem P2M_GlobalTheory_RatDuality_mem_range_j__of_map_eq_zero_1186bf319f06 (D : LatData O G VT VT') (y : H1 D.ρT')
    (hy : mapH1 D.ρT' D.ρA' D.T'.mkQ (Submodule.continuous_mkQ _) (fun _ _ => rfl) y = 0) :
    y ∈ LinearMap.range D.j' := by sorry

alias «GlobalTheory».«RatDuality».«mem_range_j'_of_map_eq_zero» := P2M_GlobalTheory_RatDuality_mem_range_j__of_map_eq_zero_1186bf319f06
