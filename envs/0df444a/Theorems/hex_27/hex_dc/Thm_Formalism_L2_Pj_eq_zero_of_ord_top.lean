-- Prove2me | Theorems.hex_27.hex_dc.Thm_Formalism_L2_Pj_eq_zero_of_ord_top
-- name    : Formalism.L2.Pj.eq_zero_of_ord_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:06:02.797052+00:00
-- url     : https://prove2.me/theorems/27dcc0db-9529-5c51-b1c6-0ce9a3486b42
-- title:
--   Pj: eq zero of ord top
-- statement:
--   The Pj construction uses the eq zero of ord top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftLoc.lean#L248-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftLoc.lean#L248-L266

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps

theorem Formalism.L2.Pj.eq_zero_of_ord_top {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {A : Type*} [CommRing A] [Algebra O A] {ϖ : O} [∀ ζ : Pts O A, IsDVRAt ζ] (h : IsUnif A ϖ) (c : A)
    (hc : ∀ ζ : Pts O A, ord ϖ ζ c = ⊤) : c = 0 := by sorry
