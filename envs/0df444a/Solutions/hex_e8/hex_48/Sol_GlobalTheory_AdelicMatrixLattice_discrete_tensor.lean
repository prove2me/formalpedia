-- Prove2me | solution 1 for GlobalTheory.AdelicMatrixLattice.discrete_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:46:38.195173+00:00
-- url     : https://prove2.me/submissions/94aba0e2-30f2-48e2-b760-5e6bb218f239

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Theorems.hex_0f.hex_0c.Thm_GlobalTheory_AdelicMatrixLattice_exists_coords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdelicMatrixLattice
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.AdelicMatrixLattice
theorem _root_.solution (h : ∃ U ∈ nhds (0 : R), ∀ x : F, algebraMap F R x ∈ U → x = 0) :
    ∃ U ∈ nhds (0 : R ⊗[F] E), ∀ x : E, inclR R x ∈ U → x = 0 := by
  obtain ⟨U, hU, hx⟩ := h
  obtain ⟨n, e, b, hadd, hb⟩ := exists_coords (F := F) (E := E) R
  have h0 : e 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  refine ⟨e ⁻¹' (Set.univ.pi fun _ => U), ?_, fun x hxU => ?_⟩
  · refine e.continuous.continuousAt.preimage_mem_nhds ?_
    rw [h0]
    exact set_pi_mem_nhds Set.finite_univ fun _ _ => hU
  · refine b.injective ?_
    rw [map_zero]
    funext i
    refine hx _ ?_
    rw [← hb]
    exact hxU i (Set.mem_univ i)
end GlobalTheory.AdelicMatrixLattice
