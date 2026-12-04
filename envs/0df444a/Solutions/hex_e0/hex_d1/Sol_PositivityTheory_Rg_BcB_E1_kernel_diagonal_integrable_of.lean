-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.kernel_diagonal_integrable_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:07:00.339702+00:00
-- url     : https://prove2.me/submissions/209f42f6-7054-4ea4-8cc3-5612e7e89389

import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_9c.hex_31.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_FaceMapCompSuccAboveCastSucc
import Definitions.hex_c3.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_CutTrDZero
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_fd.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableOf
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
attribute [local instance] borelH
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution (h : RatProper) (hb : KerBasic) (hl : KerLin) (ho : F.OpEx) (hw : WtDiag) : KernelDiagonalIntegrable := by
  intro E _ _ _ a b D ι _ Φ hΦ
  obtain ⟨h1, h2⟩ := ho E a b D ι
  obtain ⟨T, hT, -⟩ := h1 Φ hΦ
  have ha : IsTestM (adjM Φ) := fun i j => (hb (ctx h D) (Φ j i) (hΦ j i)).2.2.2.1
  have ht := (h2 Φ (adjM Φ) T _ hΦ ha hT (h2 Φ Φ T T hΦ hΦ hT hT).2.2).1
  obtain ⟨c1, c2⟩ := hl (ctx h D) ι (fun i => mulM D.μ Φ (adjM Φ) i i) (fun _ => 1) fun i => ht i i
  refine ⟨2 * (a + b), fun M hM => ?_⟩
  have := hw E a b D _ c1 M hM
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) this
  have e : kerH (fun z => ∑ i, mulM D.μ Φ (adjM Φ) i i z * 1) x x = ∑ i, kerH (mulM D.μ Φ (adjM Φ) i i) x x * 1 := c2 x x
  exact congrArg (fun z : ℂ => ENNReal.ofReal (wt x ^ (-(2 * M : ℤ))) * ‖z‖ₑ)
    ((Finset.sum_congr rfl fun i _ => (mul_one _).symm).trans e.symm)
end PositivityTheory.Rg.BcB.E1
