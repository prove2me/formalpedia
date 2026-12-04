-- Prove2me | solution 1 for GlobalTheory.BSP.TopBasisCons.sum_sub_sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:02:22.086931+00:00
-- url     : https://prove2.me/submissions/0abf973f-480e-4c74-9c1f-e9a484408b40

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_3c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfSpanOfStrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.TopBasisCons
variable {S A : Type} [CommRing S] [CommRing A] {s : S →+* A} {I : Ideal S} {ι : Type} {b : ι → A}
namespace GlobalTheory.BSP.TopBasisCons
theorem _root_.solution {f : ι → S} {n : ℕ} {F G : Finset ι} (hF : ∀ i, i ∉ F → f i ∈ I ^ n)
    (hG : ∀ i, i ∉ G → f i ∈ I ^ n) :
    ∑ i ∈ F, s (f i) * b i - ∑ i ∈ G, s (f i) * b i ∈ (I ^ n).map s := by
  classical
  rw [← Finset.sum_sdiff (Finset.inter_subset_left : F ∩ G ⊆ F),
    ← Finset.sum_sdiff (Finset.inter_subset_right : F ∩ G ⊆ G), add_sub_add_right_eq_sub]
  refine sub_mem (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem s (hG i fun h => ?_)))
    (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem s (hF i fun h => ?_)))
  · exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hi).1, h⟩)
  · exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_inter.2 ⟨h, (Finset.mem_sdiff.1 hi).1⟩)
end GlobalTheory.BSP.TopBasisCons
