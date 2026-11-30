-- Prove2me | solution 1 for GlobalTheory.Cyc.FontW.lattice_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:21:51.759496+00:00
-- url     : https://prove2.me/submissions/a5fc6018-604a-43c8-bb2a-8ef7f3d60474

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_89.Thm_GlobalTheory_Cyc_FontW_Cpl_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FontW
namespace GlobalTheory.Cyc.FontW
theorem _root_.solution {F O V : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [CommRing O] [Algebra O F] [AddCommGroup V] [Module F V] [Module O V] [IsScalarTower O F V]
    [TopologicalSpace V] [IsModuleTopology F V] (T : Submodule O V) (fg : T.FG)
    (hspan : Submodule.span F (T : Set V) = ⊤) (u : ℕ)
    (hu : {x : F | ∃ o : O, x = u • algebraMap O F o} ∈ 𝓝 0) :
    {v : V | ∃ t ∈ T, v = u • t} ∈ 𝓝 0 := by
  obtain ⟨n, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have hs : Function.Surjective (Fintype.linearCombination F t) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, ← hspan, ← ht,
      Submodule.span_span_of_tower]
  have ho := IsModuleTopology.isOpenMap_of_surjective hs
  have h1 : Set.pi Set.univ (fun _ : Fin n => {x : F | ∃ o : O, x = u • algebraMap O F o}) ∈
      𝓝 (0 : Fin n → F) := set_pi_mem_nhds Set.finite_univ fun _ _ => hu
  have h2 := ho.image_mem_nhds h1
  rw [map_zero] at h2
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨x, hx, rfl⟩
  choose o ho using fun i => hx i (Set.mem_univ i)
  refine ⟨∑ i, o i • t i, sum_mem fun i _ => T.smul_mem _ (ht ▸ Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  rw [Fintype.linearCombination_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ho i, smul_assoc, algebraMap_smul]
end GlobalTheory.Cyc.FontW
