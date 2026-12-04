-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.avg_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:02:31.688369+00:00
-- url     : https://prove2.me/submissions/13407e45-6fac-494c-9666-5970a6378a54

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_8a.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_HeckeSumP
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig
open PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
theorem _root_.solution (ρ : Representation ℂ H V) (S : Subgroup H) [Fintype (H ⧸ S)] (z : V)
    (hz : ∀ h ∈ S, ρ h z = z) (j : H) :
    ρ j (∑ r : H ⧸ S, ρ r.out z) = ∑ r : H ⧸ S, ρ r.out z := by
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm j) _ _ (fun r => ?_)
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S (j * r.out)
  have e : (MulAction.toPerm j r : H ⧸ S) = (QuotientGroup.mk (j * r.out) : H ⧸ S) := by
    rw [MulAction.toPerm_apply]
    exact (congrArg (j • ·) (QuotientGroup.out_eq' r)).symm.trans (MulAction.Quotient.smul_mk S j r.out)
  rw [e, hs, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hz s s.2]
end PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
