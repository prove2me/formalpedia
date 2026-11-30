-- Prove2me | solution 1 for Formalism.ExponentWindows.finrank_submodule_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:43:59.298363+00:00
-- url     : https://prove2.me/submissions/bd2898f9-79ee-44ea-a326-f0c23754c4e5

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Module
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (s : Submodule O (Fin r → O)) : finrank O s ≤ r := by
  exact (Submodule.finrank_le s).trans (Module.finrank_fin_fun O).le
end Formalism.ExponentWindows
