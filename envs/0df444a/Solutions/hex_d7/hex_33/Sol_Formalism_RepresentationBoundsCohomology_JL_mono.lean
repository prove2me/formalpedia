-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:28:21.876137+00:00
-- url     : https://prove2.me/submissions/6a76e281-7f93-45ce-8e31-362c168aa27d

import Definitions.hex_9f.hex_34.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Statement
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul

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
theorem _root_.solution : StatMono := by
  intro O _ ℓ H₁ H₂ _ _ _ _ Hf₁ Hf₂ g e e' hee h κ hκ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hee
  rw [pow_add, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (h κ hκ)
end Formalism.RepresentationBoundsCohomology.JL
