-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.finsum_mulQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:26:54.884303+00:00
-- url     : https://prove2.me/submissions/b6fa0831-e3d9-4964-85eb-6c82cba44f0e

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {α : Type*} (f : α → ℚ) (c : ℚ) : (∑ᶠ a, f a) * c = ∑ᶠ a, f a * c := by
  exact finsum_mul f c
end Formalism.MainNotions.ColumnSystems.Pf
