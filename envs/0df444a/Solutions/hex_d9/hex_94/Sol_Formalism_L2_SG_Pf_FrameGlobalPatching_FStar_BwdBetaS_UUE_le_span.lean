-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.UUE_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:20.787078+00:00
-- url     : https://prove2.me/submissions/d1f4b542-ad5a-4c2e-b364-0f946716af86

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_93.hex_73.Thm_Formalism_L2_SG_NGCut_CorankRelation_Xsp_le_span
import Theorems.hex_c5.hex_14.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_fvec_last
import Theorems.hex_78.hex_00.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Xsp_le_span
import Theorems.hex_4f.hex_27.Thm_Formalism_L2_SG_Pf_ScalarFramePf_span_left_le
import Theorems.hex_b9.hex_08.Thm_Formalism_L2_SG_Pf_ScalarFramePf_span_right_le
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_3d.hex_b3.Thm_PI_FRS_fvec_last
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open BwdCut BwdBetaCut BwdBetaS OmP Formalism.L2.SG.Pf.ScalarFramePf Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
theorem _root_.solution (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS T') (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) :
    UUE Λ F F' ≤ Submodule.span D.host.E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec)) := by
  set W := Submodule.span D.host.E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec))
  have hz1 : F.zt ∈ W := by
    rw [hz]; exact span_left_le F F' (Submodule.subset_span ⟨Fin.last _, fvec_last _⟩)
  have hz2 : F'.zt ∈ W := by
    rw [hz']; exact span_right_le F F' (Submodule.subset_span ⟨Fin.last _, fvec_last _⟩)
  have hUU : UU Λ F F' ≤ W.restrictScalars (𝓞 D.host.E) := by
    unfold UU
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · intro v hv; exact span_left_le F F' (Xsp_le_span F (Submodule.mem_inf.1 hv).2)
    · rw [Submodule.span_le]; rintro _ rfl; exact hz1
    · intro v hv; exact span_right_le F F' (Xsp_le_span F' (Submodule.mem_inf.1 hv).2)
    · rw [Submodule.span_le]; rintro _ rfl; exact hz2
  exact Submodule.span_le.2 fun v hv => hUU hv
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
