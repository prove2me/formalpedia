-- Prove2me | Theorems.hex_09.hex_01.Thm_Formalism_MainNotions_TestSideCounting_Ifirst_emb
-- name    : Formalism.MainNotions.TestSideCounting.Ifirst_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:50:44.583062+00:00
-- url     : https://prove2.me/theorems/0901ea45-2fb7-56f5-ad7c-b55f4029dacc
-- title:
--   Test Side Counting: Ifirst emb
-- statement:
--   The Test Side Counting construction uses the Ifirst emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstDtop.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstDtop.lean#L52-L60

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
import Theorems.hex_5f.hex_fb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_columns_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  {r k : ℕ}

theorem Formalism.MainNotions.TestSideCounting.Ifirst_emb (hrk : r ≤ k) (i : Fin r) :
    (Ifirst r k).orderEmbOfFin (first_columns_card hrk) i = Fin.castLE hrk i := by sorry
