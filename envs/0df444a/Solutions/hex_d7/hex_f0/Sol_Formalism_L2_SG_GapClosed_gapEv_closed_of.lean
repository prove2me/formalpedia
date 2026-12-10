-- Prove2me | solution 1 for Formalism.L2.SG.GapClosed.gapEv_closed_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:49:06.121755+00:00
-- url     : https://prove2.me/submissions/0096533b-e54b-448d-8cc0-8ccc3da14021

import Definitions.hex_bd.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSGap
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_e1.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GapClosed
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_65.hex_5f.Thm_Formalism_L2_SG_ResidEvFree_residEv_closed_free
import Theorems.hex_f5.hex_eb.Thm_Formalism_L2_SG_ThmSOwn_gapRowT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GapClosed
namespace Formalism.L2.SG.GapClosed
theorem _root_.solution (𝒞 : FamClass) (hT : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → TuSize Fm) :
    Closed 𝒞 fun Fm _ => 𝒞 Fm → Formalism.L2.SG.LoopsTies.GapEv Fm := by
  obtain ⟨e, he, H⟩ := Formalism.L2.SG.ThmSOwn.gapRowT (𝒞 := 𝒞) (Formalism.L2.SG.ResidEvFree.residEv_closed_free 𝒞)
  refine ⟨e, he, fun eps h1 h2 => ?_⟩
  obtain ⟨K, hK⟩ := H eps h1 h2
  exact ⟨K, fun Fm CH hc hL _ => hK Fm CH ⟨hc, hT Fm hc⟩ hL ⟨hc, hT Fm hc⟩⟩
end Formalism.L2.SG.GapClosed
