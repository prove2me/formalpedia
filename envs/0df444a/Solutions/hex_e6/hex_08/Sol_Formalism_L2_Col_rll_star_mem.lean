-- Prove2me | solution 1 for Formalism.L2.Col.rll_star_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:24.677828+00:00
-- url     : https://prove2.me/submissions/0a40f5ab-962a-41da-aedd-c4467b7c6b4d

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] [StarRing E] (n : ℕ) [NeZero n] (ST : Finset (Pl E))
variable {ST} {π : 𝓞 E}
namespace Formalism.L2.Col
theorem _root_.solution {a : E} (ha : a ∈ intOE E) : star a ∈ intOE E := by
  obtain ⟨r, rfl⟩ := ha
  exact ⟨cO E r, rfl⟩
end Formalism.L2.Col
