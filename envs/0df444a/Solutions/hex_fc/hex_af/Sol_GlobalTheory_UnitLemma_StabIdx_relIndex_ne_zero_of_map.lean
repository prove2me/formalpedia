-- Prove2me | solution 1 for GlobalTheory.UnitLemma.StabIdx.relIndex_ne_zero_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:08:44.211989+00:00
-- url     : https://prove2.me/submissions/782ee161-7984-4cd9-a744-94d4997535a1

import Mathlib
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapInlMemStLat
import Definitions.hex_c7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeftStatement
import Definitions.hex_c6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralClosureFgFiniteEtaleDvrStatement
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StabilizerRelIndexIntUnitsNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.StabIdx
namespace GlobalTheory.UnitLemma.StabIdx
theorem _root_.solution {G X : Type} [Group G] [Finite X] (H K : Subgroup G) (f : K → X)
    (hf : ∀ a b : K, f a = f b → (a : G)⁻¹ * b ∈ H) : H.relIndex K ≠ 0 := by
  classical
  haveI : Finite (K ⧸ H.subgroupOf K) := by
    refine Finite.of_injective (fun q : K ⧸ H.subgroupOf K => f q.out) ?_
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simpa using hf _ _ h
  exact Subgroup.index_ne_zero_of_finite
end GlobalTheory.UnitLemma.StabIdx
