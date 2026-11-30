-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.src
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:38:45.831892+00:00
-- url     : https://prove2.me/submissions/db627418-71b6-4572-9a71-2da62d834628

import Definitions.hex_9f.hex_34.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Statement
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
import Theorems.hex_26.hex_3e.Thm_Formalism_RepresentationBoundsCohomology_JL_prodB_lift
import Theorems.hex_92.hex_c8.Thm_Formalism_RepresentationBoundsCohomology_JL_prodA_lift
import Theorems.hex_47.hex_24.Thm_Formalism_RepresentationBoundsCohomology_N2_lifting_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JL
theorem _root_.solution : StatSrc := by
  intro ℓ _ H₁ H₂ _ _ _ _ Hf₁ Hf₂ g e h
  rcases h with h | h | h
  · exact prodB_lift ℓ Hf₁ Hf₂ g e h
  · exact prodA_lift ℓ Hf₁ Hf₂ g e h
  · obtain ⟨K₁, K₂, _, _, _, _, Kf₁, Kf₂, hh, res₂, cor₁, cor₂, n, E, b1, b2, b3, b4, b5, b6, rfl⟩ := h
    refine lifting_theorem.2.2 ℓ K₁ K₂ H₁ H₂ Kf₁ Kf₂ Hf₁ Hf₂ hh g res₂ cor₁ cor₂ n E b1 b2 b3 b4 b5 ?_
    rcases b6 with b6 | b6
    · exact prodB_lift ℓ Kf₁ Kf₂ hh E b6
    · exact prodA_lift ℓ Kf₁ Kf₂ hh E b6
end Formalism.RepresentationBoundsCohomology.JL
