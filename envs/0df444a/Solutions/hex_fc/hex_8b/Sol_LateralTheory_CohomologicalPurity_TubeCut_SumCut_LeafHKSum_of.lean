-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.SumCut.LeafHKSum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:36.400234+00:00
-- url     : https://prove2.me/submissions/72fae0b3-c825-4f8a-915e-f3805c7135ea

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b6.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSumPf
import Theorems.hex_93.hex_c2.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_HKSumPf_comp_glue
import Theorems.hex_51.hex_4b.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_HKSumPf_ext_cochain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut
open HKSumPf
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut
theorem _root_.solution : LeafHKSum := by
  intro R _ F A K c hc' n
  obtain ⟨hc⟩ := hc'
  have key : ∀ (a : A) (z : Cocycle c.pt (res R F) n),
      HK.pull R (c.inj a) F n (CohomologyClass.mk z) =
        CohomologyClass.mk (zcomp (Cocycle.ofHom (c.inj a)) z (zero_add n)) := fun _ _ => rfl
  constructor
  · let Φ : HK R c.pt F n →+ (∀ a, HK R (K a) F n) := AddMonoidHom.pi fun a => HK.pull R (c.inj a) F n
    change Function.Injective Φ
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := x.mk_surjective
    have h1 : ∀ a, ∃ β : Cochain (K a) (res R F) (n - 1),
        δ (n - 1) n β = (Cochain.ofHom (c.inj a)).comp z.1 (zero_add n) := by
      intro a
      have := congrFun hx a
      change HK.pull R (c.inj a) F n (CohomologyClass.mk z) = 0 at this
      rw [key, CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ (n - 1) (by omega)] at this
      exact this
    choose β hβ using h1
    rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ (n - 1) (by omega)]
    refine ⟨glue hc β, ext_cochain hc fun a => ?_⟩
    rw [← δ_ofHom_comp, comp_glue, hβ]
  · intro f
    have h1 : ∀ a, ∃ z : Cocycle (K a) (res R F) n, CohomologyClass.mk z = f a := fun a => (f a).mk_surjective
    choose z hz using h1
    have hcoc : δ n (n + 1) (glue hc fun a => (z a).1) = 0 := by
      refine ext_cochain hc fun a => ?_
      rw [← δ_ofHom_comp, comp_glue, Cochain.comp_zero]
      exact Cocycle.δ_eq_zero _ _
    refine ⟨CohomologyClass.mk (Cocycle.mk _ (n + 1) rfl hcoc), funext fun a => ?_⟩
    show HK.pull R (c.inj a) F n _ = _
    rw [key, ← hz a]
    congr 1
    exact Cocycle.ext (comp_glue hc _ a)
end LateralTheory.CohomologicalPurity.TubeCut.SumCut
