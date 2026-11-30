-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenOnAgree_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:24.956157+00:00
-- url     : https://prove2.me/submissions/9b24892e-6c49-4eb6-8d22-fc5412ea4b11

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf
import Theorems.hex_64.hex_58.Thm_LateralTheory_EtaleTrace_Cov_spec_ext
import Theorems.hex_52.hex_fa.Thm_LateralTheory_EtaleTrace_Cov_gU_eq
import Theorems.hex_ba.hex_1a.Thm_LateralTheory_EtaleTrace_Cov_pt_eq
import Theorems.hex_04.hex_29.Thm_LateralTheory_EtaleTrace_Cov_germ_agree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k : Type} [Field k] {N : ℕ}
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution : GenOnAgree := by
  intro k _ X _ p N w U U' πU πU' hG hG'
  by_cases hE : IsEmpty ↥(pullback U.ι U'.ι : Scheme.{0})
  · exact isInitialOfIsEmpty.hom_ext _ _
  rw [not_isEmpty_iff] at hE
  obtain ⟨z⟩ := hE
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨_, trivial, (pullback.fst U.ι U'.ι z).2⟩
  have hη' : genericPoint X ∈ U' :=
    ((genericPoint_spec X).mem_open_set_iff U'.isOpen).2 ⟨_, trivial, (pullback.snd U.ι U'.ι z).2⟩
  let ι := pullback.lift (U.fromSpecStalkOfMem _ hη) (U'.fromSpecStalkOfMem _ hη')
    (by rw [Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι])
  have : IsReduced (pullback U.ι U'.ι : Scheme.{0}) := isReduced_of_isOpenImmersion (pullback.fst U.ι U'.ι ≫ U.ι)
  have : IsDominant ι := by
    constructor
    let e := pullback.fst U.ι U'.ι ≫ U.ι
    have he : Topology.IsEmbedding e.base := e.isOpenEmbedding.isEmbedding
    let c : Spec (X.presheaf.stalk (genericPoint X)) := IsLocalRing.closedPoint _
    have hc : e (ι c) = genericPoint X := by
      have : ι ≫ e = X.fromSpecStalk (genericPoint X) := by
        show ι ≫ pullback.fst _ _ ≫ U.ι = _
        rw [pullback.lift_fst_assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
      rw [show e (ι c) = (ι ≫ e) c from rfl, this]
      exact Scheme.fromSpecStalk_closedPoint
    refine Dense.mono (Set.singleton_subset_iff.2 (Set.mem_range_self c)) ?_
    rw [dense_iff_closure_eq, he.closure_eq_preimage_closure_image, Set.image_singleton]
    erw [hc, (genericPoint_spec X).def]
    rfl
  refine ext_of_isDominant ι ?_
  rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, gU_eq, gU_eq]
  exact spec_ext _ _ (pt_eq p w U U' πU πU' hG hG' hη hη') _ _
    (fun W hy hy' s => germ_agree p w U U' πU πU' hG hG' hη hη' W hy hy' s)
end LateralTheory.EtaleTrace.Cov
