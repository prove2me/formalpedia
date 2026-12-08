-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.global_reduction_of_packets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:12:53.571767+00:00
-- url     : https://prove2.me/submissions/63354bc6-e69a-4349-aa56-88f9783f53a0

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Definitions.hex_61.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GlobalReductionOfCompatibleFamily
import Theorems.hex_82.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_linkIn_of
import Theorems.hex_4d.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_Loss_slope_loss_lemma_family
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_2c.hex_b1.Thm_Formalism_MainNotions_GlobalTheoryTheory_gram0Def
import Theorems.hex_c9.hex_62.Thm_Formalism_MainNotions_StandardLattice_column_lemma_family_of_definite
import Theorems.hex_c4.hex_f1.Thm_Formalism_MainNotions_TaylorLogMetric_AdmF_of
import Theorems.hex_8c.hex_35.Thm_Formalism_MainNotions_UnusedSlot33_field_lemmas_except_seven
import Theorems.hex_20.hex_0b.Thm_Formalism_MainNotions_UnusedSlot33_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_43.hex_c6.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_a9.hex_86.Thm_Formalism_MainNotions_linkGLOBAL_pk
import Theorems.hex_6e.hex_79.Thm_Formalism_MainNotions_product_first_zeroth_parts_AdmF_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk NumberField
attribute [instance] CurveObj.nf
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (Cabs CH C0 eL C3 crystallineComparison C22 : ℝ)
    (hCabs : 0 ≤ Cabs) (hCH : 0 < CH) (heL : 0 ≤ eL) (hC0 : 1 ≤ C0)

    (O : GlobalObjF Fm)

    (hT : GlobalTiesF O)

    (hK : GlobalChoicesF O)

    (hC : GlobalClaimsF O C22)

    (hF3 : StandardLattice.FamilyTheoremThreeAdmitted Fm)

    (s59 : ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, UnusedSlot33.division_rows_rational_lattice (Fm.D x i))
    (s22 : TaylorLogMetric.StatementFamilyConstant Fm C22) (s23 : flipTwoThree.KudlaFamilyStatement Fm) (s24 : StandardLattice.KudlaFamilyStatement Fm C3) (s10 : product_first_zeroth_parts.KudlaFamilyStatement Fm crystallineComparison) :
    Fm.CoverAll → TuSize Fm → DGamSize Fm → LinkGLOBAL Fm Cabs CH C0 Cabs eL := by
  intro hCov hTu hDG hCh hIn
  obtain ⟨tVol, tOm, tFree, tTh, t7, tCV, t10⟩ := linkIn_of Fm C3 C22 O hT hK hC hF3 s59 s24
  have provedFiveF : LocalQuadraticParts.SlopeLossFamily Fm eL := by
    obtain ⟨C5, c6, Cb, -, -, -, -, cTT, cBad, -⟩ := hCh
    exact Loss.slope_loss_lemma_family Fm Cb eL heL cTT cBad hIn.1 hCov
  obtain ⟨C₅, h59a⟩ := UnusedSlot33.field_lemmas_except_seven
  have h59 : UnusedSlot33.ConclusionOnFamily Fm 100 C₅ := fun x hx i => by
    obtain ⟨p1, p2, p3, p4, p5, p5c, p6, p8⟩ := h59a (Fm.D x i) (Fm.L x i).sc
    exact ⟨p1, p2, p3, p4, p5, p5c, p6, s59 x hx i, p8⟩
  have h24 := s24 ⟨hF3, StandardLattice.column_lemma_family_of_definite Fm 100 C₅ h59 (fun _ _ => gram0Def _)⟩ tVol
  have h4p : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev :=
    fun x hx i => (h24.2.2.2.2.2.1 x hx i).2.2.2.1
  have h22 : TaylorLogMetric.ConclusionOnFamily Fm C22 := s22 (TaylorLogMetric.AdmF_of Fm (fun x i => UnusedSlot33.ramification_two_and_conjugation_at_q_and_d _))
  have h10 : product_first_zeroth_parts.ConclusionOnFamily Fm crystallineComparison := s10 (product_first_zeroth_parts.AdmF_of Fm C22 100 C₅ h22 h59 h4p t10)
  have provedFourF : LocalQuadraticParts.SlopeLemmaFamily Fm := Places.slope_lemma_link_form Fm Cabs CH C0 crystallineComparison (by linarith) h10 hTu hCh hIn
  exact linkGLOBAL_pk Fm Cabs CH C0 eL C3 crystallineComparison C22 hCabs hCH heL hC0 s59 s22 s23 s24 s10 provedFourF provedFiveF hF3 tVol
    tOm tFree tTh t7 (Places.settingF_of Fm hTu) tCV t10 hCov hTu hDG hCh hIn
end Formalism.L2.GlobalTheoryTheory
