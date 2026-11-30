-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:39:08.065948+00:00
-- url     : https://prove2.me/submissions/d8a47866-92d9-4f6a-b96d-a47838e8fb39

import Definitions.hex_9f.hex_34.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Statement
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
import Theorems.hex_00.hex_38.Thm_Formalism_RepresentationBoundsCohomology_JL_natCast_pow_smul
import Theorems.hex_7c.hex_64.Thm_Formalism_RepresentationBoundsCohomology_N2_natCast_pow_smul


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
theorem _root_.solution : StatScal := by
  intro ℓ _ O _ _ H₁ H₂ _ _ _ _ _ _ _ _ Hf₁ Hf₂ g e
  constructor
  · intro h κ hκ
    obtain ⟨κ₁, h₁, h₂⟩ := h κ hκ
    exact ⟨κ₁, h₁, by rw [← natCast_pow_smul ℓ]; exact h₂⟩
  · intro h κ hκ
    obtain ⟨κ₁, h₁, h₂⟩ := h κ hκ
    exact ⟨κ₁, h₁, by rw [natCast_pow_smul ℓ (O := O)]; exact h₂⟩
end Formalism.RepresentationBoundsCohomology.JL
