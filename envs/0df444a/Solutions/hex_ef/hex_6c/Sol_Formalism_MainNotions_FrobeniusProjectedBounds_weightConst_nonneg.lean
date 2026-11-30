-- Prove2me | solution 1 for Formalism.MainNotions.FrobeniusProjectedBounds.weightConst_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:51.095382+00:00
-- url     : https://prove2.me/submissions/bc1708f2-2637-41e3-873b-da86a66ea0fd

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrobeniusProjectedBounds
open Formalism.BasicNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.FrobeniusProjectedBounds
theorem _root_.solution (D : D7) (u : D.what₂.Word) : 0 ≤ c0 D.s u := by
  unfold c0 dimPi
  refine div_nonneg (mul_nonneg ?_ ?_) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · exact (D.s.volN_pos u).le
  · exact (D.s.volH_pos u).le
end Formalism.MainNotions.FrobeniusProjectedBounds
