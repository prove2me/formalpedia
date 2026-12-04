-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.RealDecompL.liftGPosC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:29.095558+00:00
-- url     : https://prove2.me/submissions/00a9e7f4-acf1-48b7-bff7-4f4ef16a5e3a

import Mathlib
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Theorems.hex_05.hex_1f.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_realDecompC_of
import Theorems.hex_a3.hex_6b.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_gv_eq_embedding
import Theorems.hex_98.hex_8b.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_gx_pos_of
import Theorems.hex_be.hex_13.Thm_Formalism_L2_SG_Pf_RowForm_realDecomp_G_ne
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_7b.hex_7b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_rdE_pos
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos
import Theorems.hex_3e.hex_5e.Thm_Formalism_MainNotions_rdE_pos
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompL
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RowForm.RealDecompL
theorem _root_.solution (κ : TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
    (hAt : ∀ t : TermDef.Term D u u' (X.Fu u) (Y.what₂ u), t.G ≠ 0 → t.relevant → ∃ w, t.atPt w)
    (hTP : ∀ (t : TermDef.Term D u u' (X.Fu u) (Y.what₂ u)) (w : Point D.host.E (D.R.rS + 1)), t.atPt w →
      LocalSplitGroups.TotPos (LocalSplitGroups.Gpt (D.mem u).A.T (D.mem u').A.T w)) :
    LiftGPosC X Y u u' κ := by
  intro R ρ s hs v
  have hG : s.1.G ≠ 0 := realDecomp_G_ne (s := s.1) (h := s.2.1)
  have hex := (realDecompC_of X Y u u' hAt s.1 hs hG).1
  have hγ : RealObj.IsPtRep X u u' (PairVal.ptOf s.1.toTerm)
      (RealObj.gamW X u u' (PairVal.ptOf s.1.toTerm)) := by
    unfold RealObj.gamW
    rw [dif_pos hex]
    exact hex.choose_spec
  have hw : s.1.toTerm.atPt (PairVal.ptOf s.1.toTerm) := by
    obtain ⟨w, hw⟩ := hAt s.1.toTerm hG hs
    have hx : ∃ w, s.1.toTerm.atPt w ∧ s.1.toTerm.relevant := ⟨w, hw, hs⟩
    unfold PairVal.ptOf
    rw [dif_pos hx]
    exact hx.choose_spec.1
  have hT := hTP s.1.toTerm _ hw (X.pl v)
  have he := congrArg Complex.re (gv_eq_embedding X u u' (PairVal.ptOf s.1.toTerm) _ hγ v)
  rw [Complex.ofReal_re] at he
  refine gx_pos_of X u u' _ v _ (Formalism.MainNotions.LocalModelPeriodLattices.rdE_pos D).ne' ?_
  rw [he]
  exact hT
end Formalism.L2.SG.Pf.RowForm.RealDecompL
