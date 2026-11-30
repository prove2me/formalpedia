-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.zc_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:52:25.74819+00:00
-- url     : https://prove2.me/submissions/e42e88b8-0af3-4ef1-a96e-e1de2faebf2e

import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Definitions.hex_4f.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescOSepPf
import Theorems.hex_00.hex_58.Thm_LateralTheory_CohomologicalPurity_Cl_sres_comp
import Theorems.hex_1e.hex_91.Thm_LateralTheory_CohomologicalPurity_Cl_sres_zero
import Theorems.hex_a4.hex_e5.Thm_LateralTheory_CohomologicalPurity_Cl_smap_res
import Theorems.hex_44.hex_73.Thm_LateralTheory_CohomologicalPurity_Cl_mem_Zc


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution {R : Type} [CommRing R] {K : Cx R} {n : ℤ} {X' X : Scheme.{0}} (f : X' ⟶ X) (U' : X'.Opens)
    (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U) (a : Sec (K.X n) X) (ha : a ∈ Zc K U n) : Sec.res f a ∈ Zc K U' n := by
  rw [mem_Zc] at ha ⊢
  refine ⟨?_, ?_⟩
  · rw [sres_comp, ← Scheme.Hom.resLE_comp_ι f h, ← sres_comp, ha.1, sres_zero]
  · rw [smap_res, ha.2, sres_zero]
end LateralTheory.CohomologicalPurity.Cl
