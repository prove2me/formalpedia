-- Prove2me | solution 1 for Formalism.MainNotions.N.subsum_crys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:24.747985+00:00
-- url     : https://prove2.me/submissions/e43acdfb-d54d-4c90-94ad-99dadea8735e

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_44.hex_58.Thm_Formalism_MainNotions_N_cj_sub
import Theorems.hex_ad.hex_a8.Thm_Formalism_MainNotions_N_cj_image
import Theorems.hex_6a.hex_68.Thm_Formalism_MainNotions_N_sumRho_apply
import Theorems.hex_cc.hex_e7.Thm_Formalism_MainNotions_N_cj_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
variable {PD}
variable {ι : Type} {k : ℕ} (Ms : ι → G →* Matrix (Fin k) (Fin k) LL)
  (hc : ∀ x v, Continuous fun g => (Ms x g).mulVec v)
include hc
namespace Formalism.MainNotions.N
theorem _root_.solution (hF : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAt PD LL O) {S : (K →ₐ[Qp] LL) → Set ℤ}
    (hcr : ∀ x, IsCrys PD (matRep (Ms x))) (hS : ∀ x τ, JumpsInV PD (matRep (Ms x)) τ (S τ))
    (A : GRep G Qp LL O) (hA : IsSubOfSums A.ρ (fun x => ⇑(Ms x))) :
    IsCrys PD A.ρ ∧ ∀ τ, JumpsInV PD A.ρ τ (S τ) := by
  obtain ⟨m, xs, j, hj, hje⟩ := hA
  try dsimp only at hje
  have hM : ∀ x, CJ PD (GRep.mat (Qp := Qp) (O := O) Ms hc x) S := fun x => by
    unfold CJ
    exact ⟨hcr x, hS x⟩
  have hB := cj_sum Ms hc hF hM m xs
  have hR : ∀ g, ∀ u ∈ LinearMap.range j, sumRho Ms xs g u ∈ LinearMap.range j := by
    intro g u hu
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hu
    exact LinearMap.mem_range.2 ⟨A.ρ g v, (hje g v).trans (sumRho_apply Ms xs g (j v)).symm⟩
  have hsub := cj_sub hF (GRep.sum (Qp := Qp) (O := O) Ms hc xs) (LinearMap.range j) hR hB
  have h2 : ∀ g (y : ↥(LinearMap.range j)),
      ((LinearEquiv.ofInjective j hj).symm : ↥(LinearMap.range j) →ₗ[LL] A.V)
        (((GRep.sum (Qp := Qp) (O := O) Ms hc xs).sub (LinearMap.range j) hR).ρ g y) =
      A.ρ g (((LinearEquiv.ofInjective j hj).symm : ↥(LinearMap.range j) →ₗ[LL] A.V) y) := by
    intro g y
    apply hj
    have e1 : ∀ z : ↥(LinearMap.range j), j ((LinearEquiv.ofInjective j hj).symm z) = z := fun z => by
      first
        | exact LinearEquiv.apply_ofInjective_symm hj z
        | exact LinearEquiv.apply_ofInjective_symm j hj z
        | simp
    calc j ((LinearEquiv.ofInjective j hj).symm (((GRep.sum (Qp := Qp) (O := O) Ms hc xs).sub
          (LinearMap.range j) hR).ρ g y))
        = sumRho Ms xs g (y : Fin m → Fin k → LL) := e1 _
      _ = fun a => (Ms (xs a) g).mulVec ((y : Fin m → Fin k → LL) a) := sumRho_apply Ms xs g _
      _ = fun a => (Ms (xs a) g).mulVec (j ((LinearEquiv.ofInjective j hj).symm y) a) := by
          first | rw [e1 y] | simp only [e1 y]
      _ = j (A.ρ g ((LinearEquiv.ofInjective j hj).symm y)) := (hje g _).symm
  have hA' := cj_image hF ((GRep.sum (Qp := Qp) (O := O) Ms hc xs).sub (LinearMap.range j) hR) A
    ((LinearEquiv.ofInjective j hj).symm : ↥(LinearMap.range j) →ₗ[LL] A.V) h2
    (LinearEquiv.ofInjective j hj).symm.surjective hsub
  unfold CJ at hA'
  exact hA'
end Formalism.MainNotions.N
