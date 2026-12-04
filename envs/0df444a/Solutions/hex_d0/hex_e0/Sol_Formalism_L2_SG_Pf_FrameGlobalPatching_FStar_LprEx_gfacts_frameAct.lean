-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx.gfacts_frameAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:41:25.774807+00:00
-- url     : https://prove2.me/submissions/fb43a93b-4905-4ac9-afa5-07a5dc110567

import Mathlib
import Definitions.hex_83.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfM
import Definitions.hex_3c.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprExistA
import Theorems.hex_b8.hex_94.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LprEx_gfacts_move
import Theorems.hex_0f.hex_9c.Thm_Formalism_L2_SG_Pf_ScalarFramePf_GDl_frameAct_r
import Theorems.hex_6d.hex_76.Thm_Formalism_L2_SG_Pf_ScalarFramePf_GDl_frameAct_top
import Theorems.hex_93.hex_25.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Gom_frameAct
import Theorems.hex_ca.hex_c5.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Xs_frameAct_inv
import Theorems.hex_3b.hex_00.Thm_Formalism_L2_SG_Pf_ScalarFramePf_frameAct_last_sub
import Theorems.hex_65.hex_e8.Thm_Formalism_L2_SG_Pf_ScalarFramePf_span_frameAct_inv
import Theorems.hex_0d.hex_80.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__frameAct_77f4e667ca94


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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
  Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {f g1 h : Fin (D.R.rS + 1) → (VS D).V}
    {β : (VS D).V ≃ₗ[D.host.E] (VS D).V} (ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E))
    (h1 : ∀ a b, b < a → ξ a b = 0) (h2 : ∀ a, ξ a a = 1) (hG : GFacts Λ f g1 (frameAct h ξ⁻¹) β) :
    GFacts Λ f g1 h β := by
  have hη := inv_unitri ξ h1 h2
  refine gfacts_move hG (Xs_frameAct_inv h ξ h1 h2) (span_frameAct_inv h ξ h1 h2) ?_
    (GDl_frameAct_top f h ξ⁻¹ hη.1 hη.2) (GDl_frameAct_r f h ξ⁻¹ hη.1 hη.2)
    (Gom'_frameAct f h ξ⁻¹ hη.1 hη.2) (Gom_frameAct f h ξ⁻¹ hη.1 hη.2)
  exact frameAct_last_sub h ξ⁻¹ (hη.2 _)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx
