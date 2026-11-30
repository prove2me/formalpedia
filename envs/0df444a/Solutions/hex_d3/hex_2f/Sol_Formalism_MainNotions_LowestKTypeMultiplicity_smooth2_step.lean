-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.smooth2_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:33:38.211658+00:00
-- url     : https://prove2.me/submissions/1eac3c4a-b7da-48ca-9269-a62a3a9377c2

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_87.hex_4a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_curve_deriv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [-instance] instTopologicalSpaceMatrix
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (H X : Matrix (Fin n) (Fin n) ℂ)
    (hexp : ∀ t : ℝ, inUH H (NormedSpace.exp ((t : ℂ) • X)))
    (hmul : ∀ a b, inUH H a → inUH H b → inUH H (a * b))
    {Ψ : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → E} (hΨ : Smooth2 H Ψ) :
    (∀ p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ, inUH H p.1 → inUH H p.2 →
      DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, p.2 * NormedSpace.exp ((t : ℂ) • X))) 0) ∧
    Smooth2 H (fun p => deriv (fun t : ℝ => Ψ (p.1, p.2 * NormedSpace.exp ((t : ℂ) • X))) 0) := by
  have key : ∀ (U : Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ))
      (F : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → E), IsOpen U → ContDiffOn ℝ ∞ F U →
      (∀ p ∈ U, inUH H p.1 → inUH H p.2 → Ψ p = F p) → ∀ p ∈ U, inUH H p.1 → inUH H p.2 →
      HasDerivAt (fun t : ℝ => Ψ (p.1, p.2 * NormedSpace.exp ((t : ℂ) • X))) (fderiv ℝ F p (0, p.2 * X)) 0 := by
    intro U F hU hF hE p hp h1 h2
    have hc := curve_deriv p X
    have hc0 : ((p.1, p.2 * NormedSpace.exp (((0 : ℝ) : ℂ) • X)) :
        Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) = p := by
      simp
    have hFd : DifferentiableAt ℝ F p :=
      (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hFd' : HasFDerivAt F (fderiv ℝ F p)
        ((p.1, p.2 * NormedSpace.exp (((0 : ℝ) : ℂ) • X)) :
          Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) := by
      rw [hc0]; exact hFd.hasFDerivAt
    have h3 := hFd'.comp_hasDerivAt (0 : ℝ) hc
    refine h3.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ t : ℝ in nhds 0, ((p.1, p.2 * NormedSpace.exp ((t : ℂ) • X)) :
        Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) ∈ U := by
      apply hc.continuousAt.eventually_mem
      rw [hc0]; exact hU.mem_nhds hp
    filter_upwards [hev] with t ht
    exact hE _ ht h1 (hmul _ _ h2 (hexp t))
  constructor
  · intro p h1 h2
    obtain ⟨U, F, hU, hp, hF, hE⟩ := hΨ p h1 h2
    exact (key U F hU hF hE p hp h1 h2).differentiableAt
  · intro p₀ h1 h2
    obtain ⟨U, F, hU, hp, hF, hE⟩ := hΨ p₀ h1 h2
    refine ⟨U, fun p => fderiv ℝ F p (0, p.2 * X), hU, hp, ?_, ?_⟩
    · have hd := contDiffOn_fderivWithin_apply (m := ∞) hF hU.uniqueDiffOn (by simp)
      have h0 : ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ =>
          ((0, p.2 * X) : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ)) :=
        contDiff_const.prodMk ((mulR X).contDiff.comp contDiff_snd)
      have h1 : ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ =>
          (p, ((0, p.2 * X) : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ))) :=
        contDiff_id.prodMk h0
      have h2 := hd.comp h1.contDiffOn (s := U) (fun p hp => ⟨hp, Set.mem_univ _⟩)
      refine h2.congr ?_
      intro p hp
      simp only [Function.comp]
      exact (DFunLike.congr_fun (fderivWithin_of_isOpen (𝕜 := ℝ) (f := F) hU hp) _).symm
    · intro p hpU a b
      exact (key U F hU hF hE p hpU a b).deriv
end Formalism.MainNotions.LowestKTypeMultiplicity
