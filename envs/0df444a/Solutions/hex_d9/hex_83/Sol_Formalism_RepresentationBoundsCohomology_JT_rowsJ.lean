-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.rowsJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:03:41.6796+00:00
-- url     : https://prove2.me/submissions/a54e3c24-b4fb-4614-a497-61a974c947c1

import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Theorems.hex_0a.hex_cd.Thm_Formalism_RepresentationBoundsCohomology_JT_tb1Full
import Theorems.hex_aa.hex_7f.Thm_Formalism_RepresentationBoundsCohomology_JT_tb2
import Theorems.hex_9c.hex_67.Thm_Formalism_RepresentationBoundsCohomology_JT_cBle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : StatRows := by
  intro ℓ _ O _ _ _ A T' G _ _ _ _ _ M _ _ _ _ r χ E D what₂ deg Hc F t e u wm s m d U he h w hw
  obtain ⟨h1, h2, h3⟩ := h w hw
  refine ⟨h1, cBle ℓ t e what₂ s m (fun w => padicValNat ℓ (d w)) U he w hw, ?_, tb2 O _ (Hc w) (F w) (deg w) h3 ℓ _⟩
  intro ψ hψ z hz
  obtain ⟨B, hB⟩ := h2 ψ hψ z hz
  exact tb1Full ℓ O _ (F w) _ B (u w) (wm w) (s w) (m w) e (d w) (U w) hB
end Formalism.RepresentationBoundsCohomology.JT
