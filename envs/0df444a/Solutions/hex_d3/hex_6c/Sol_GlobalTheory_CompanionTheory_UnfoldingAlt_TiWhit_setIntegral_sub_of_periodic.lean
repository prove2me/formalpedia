-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.setIntegral_sub_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:33.31783+00:00
-- url     : https://prove2.me/submissions/ad82b035-8d0d-4bf9-b7ae-4126edd3ede1

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInv
import Theorems.hex_c6.hex_a1.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_image_of_map_vecLattice
import Theorems.hex_dd.hex_b1.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_vecDomain
import Theorems.hex_9b.hex_66.Thm_GroundTheory_Automorphic_FourierWhittaker_measurableSet_vecDomain
import Theorems.hex_23.hex_c0.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_comp_addEquiv
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
open GroundTheory.Automorphic.FourierWhittaker
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
theorem _root_.solution {ι : Type*} [Fintype ι] (F : (ι → 𝔸[ℚ]) → ℂ)
    (hF : ∀ ξ ∈ vecLattice ℚ ι, ∀ x, F (ξ + x) = F x) (c : ι → 𝔸[ℚ]) :
    ∫ y in vecDomain ℚ ι, F (c - y) ∂vecMeasure ℚ ι = ∫ y in vecDomain ℚ ι, F y ∂vecMeasure ℚ ι := by
  have hD := isAddFundamentalDomain_vecDomain (K := ℚ) (ι := ι)
  let T : (ι → 𝔸[ℚ]) ≃+ (ι → 𝔸[ℚ]) := AddEquiv.neg _
  have hcn : Continuous fun x : ι → 𝔸[ℚ] => -x := continuous_neg
  have h1 := setIntegral_comp_addEquiv T hcn hcn
    (isAddFundamentalDomain_image_of_map_vecLattice T hcn (fun x => by
      change x ∈ vecLattice ℚ ι ↔ -x ∈ vecLattice ℚ ι
      exact (neg_mem_iff).symm))
    (f := fun u => F (c + u)) (fun ξ hξ x => by
      rw [show c + (ξ + x) = ξ + (c + x) by abel]
      exact hF ξ hξ _)
  have h2 : ∫ y in vecDomain ℚ ι, F (c + y) ∂vecMeasure ℚ ι =
      ∫ y in vecDomain ℚ ι, F y ∂vecMeasure ℚ ι := by
    have e1 : ∫ y in vecDomain ℚ ι, F (c + y) ∂vecMeasure ℚ ι =
        ∫ y in (fun y => c + y) '' vecDomain ℚ ι, F y ∂vecMeasure ℚ ι :=
      ((measurePreserving_add_left (vecMeasure ℚ ι) c).setIntegral_image_emb
        (measurableEmbedding_addLeft c) F _).symm
    have e2 : (fun y => c + y) '' vecDomain ℚ ι = c +ᵥ vecDomain ℚ ι := rfl
    rw [e1, e2]
    refine (hD.vadd_of_comm c).setIntegral_eq hD fun l x => ?_
    exact hF l l.2 x
  calc ∫ y in vecDomain ℚ ι, F (c - y) ∂vecMeasure ℚ ι
      = ∫ y in vecDomain ℚ ι, F (c + T y) ∂vecMeasure ℚ ι := by
        refine setIntegral_congr_fun measurableSet_vecDomain fun y _ => ?_
        change F (c - y) = F (c + -y)
        rw [sub_eq_add_neg]
    _ = _ := h1.trans h2
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
