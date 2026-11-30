-- Prove2me | solution 1 for GlobalTheory.LKTrip.LevelExists.level_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:16:52.0674+00:00
-- url     : https://prove2.me/submissions/15c5ad43-a982-4c11-9127-eb21fbd8b22b

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Theorems.hex_c9.hex_bf.Thm_GlobalTheory_LKTrip_LevelExists_isOpen_intAfP
import Theorems.hex_cc.hex_89.Thm_GlobalTheory_LKTrip_LevelExists_isCompact_intAfP
import Theorems.hex_13.hex_76.Thm_GlobalTheory_LKTrip_LevelExists_isOpen_isCompact_tensorIntAlg
import Theorems.hex_e7.hex_c4.Thm_GlobalTheory_LKTrip_LevelExists_t2Space_tensor_rat_finite_algebra_moduleTopology
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.LKTrip.LevelExists
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), Nonempty G.Level := by
  intro p _ G
  haveI : T2Space (AfP p) := inferInstanceAs
    (T2Space (Πʳ v : AwayP p, [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]))
  letI : TopologicalSpace (AfP p ⊗[ℚ] G.C) := moduleTopology (AfP p) (AfP p ⊗[ℚ] G.C)
  haveI : IsModuleTopology (AfP p) (AfP p ⊗[ℚ] G.C) := ⟨rfl⟩
  haveI : IsTopologicalRing (AfP p ⊗[ℚ] G.C) := IsModuleTopology.isTopologicalRing (AfP p) _
  haveI : T2Space (AfP p ⊗[ℚ] G.C) := t2Space_tensor_rat_finite_algebra_moduleTopology (AfP p) G.C
  obtain ⟨hPo, hPc⟩ := isOpen_isCompact_tensorIntAlg (AfP p) G.C (intAfP p) (isOpen_intAfP p) (isCompact_intAfP p)
  have hOo := isOpen_intAfP p
  have hOc := isCompact_intAfP p
  set P := tensorIntAlg (AfP p) G.C (intAfP p)
  set O := intAfP p
  have hσ : Continuous (fun y : AfP p ⊗[ℚ] G.C ↦ (starT G.star (AfP p) y).unop) := by
    let σl : (AfP p ⊗[ℚ] G.C) →ₗ[AfP p] (AfP p ⊗[ℚ] G.C) :=
      { toFun := fun y ↦ (starT G.star (AfP p) y).unop
        map_add' := fun x y ↦ by simp only [map_add, MulOpposite.unop_add]
        map_smul' := by
          intro r x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul a y =>
            simp only [TensorProduct.smul_tmul', smul_eq_mul, starT_tmul, RingHom.id_apply]
          | add x y hx hy => simp only [smul_add, map_add, MulOpposite.unop_add, hx, hy, RingHom.id_apply] }
    exact IsModuleTopology.continuous_of_linearMap σl
  have hj : Continuous (algebraMap (AfP p) (AfP p ⊗[ℚ] G.C)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap (AfP p) (AfP p ⊗[ℚ] G.C))
  have hGcl : IsClosed (UPts G.star (AfP p) : Set ((AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ)) := by
    apply isClosed_eq
    · exact (Units.continuous_val.comp continuous_fst).mul
        (hσ.comp (Units.continuous_val.comp continuous_fst))
    · exact hj.comp (Units.continuous_val.comp continuous_snd)
  let g : G.GAf → ((AfP p ⊗[ℚ] G.C) × (AfP p ⊗[ℚ] G.C)ᵐᵒᵖ) × (AfP p × (AfP p)ᵐᵒᵖ) :=
    fun x ↦ (Units.embedProduct _ x.1.1, Units.embedProduct _ x.1.2)
  have hg : Topology.IsClosedEmbedding g :=
    (Units.isClosedEmbedding_embedProduct.prodMap Units.isClosedEmbedding_embedProduct).comp
      hGcl.isClosedEmbedding_subtypeVal
  let C := ((P : Set (AfP p ⊗[ℚ] G.C)) ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' (P : Set (AfP p ⊗[ℚ] G.C)))) ×ˢ
    ((O : Set (AfP p)) ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' (O : Set (AfP p))))
  have hKC : (stdLevel G O P : Set G.GAf) = g ⁻¹' C := rfl
  refine ⟨⟨⟨stdLevel G O P, ?_⟩, ?_⟩⟩
  · show IsOpen (stdLevel G O P : Set G.GAf)
    rw [hKC]
    exact hg.continuous.isOpen_preimage _ ((hPo.prod
      (MulOpposite.opHomeomorph.symm.isOpen_preimage.2 hPo)).prod
      (hOo.prod (MulOpposite.opHomeomorph.symm.isOpen_preimage.2 hOo)))
  · show IsCompact (stdLevel G O P : Set G.GAf)
    rw [hKC]
    exact hg.isCompact_preimage ((hPc.prod
      (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 hPc)).prod
      (hOc.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 hOc)))
end GlobalTheory.LKTrip.LevelExists
