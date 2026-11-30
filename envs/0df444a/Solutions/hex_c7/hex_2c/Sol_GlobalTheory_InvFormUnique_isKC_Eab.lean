-- Prove2me | solution 1 for GlobalTheory.InvFormUnique.isKC_Eab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:50:14.561335+00:00
-- url     : https://prove2.me/submissions/e1b3c89e-dc5c-49d8-ba04-5cd2e2cef43e

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_ed.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerEqOfIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.InvFormUnique
namespace GlobalTheory.InvFormUnique
theorem _root_.solution {p q : ℕ} {a b : Ix p q} (h : sameBlock a b) : IsKC (Eab a b) := by
  unfold IsKC Eab
  intro c d hcd
  rw [Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact hcd h
end GlobalTheory.InvFormUnique
