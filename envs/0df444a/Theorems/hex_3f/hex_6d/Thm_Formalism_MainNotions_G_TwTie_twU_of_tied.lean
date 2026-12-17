-- Prove2me | Theorems.hex_3f.hex_6d.Thm_Formalism_MainNotions_G_TwTie_twU_of_tied
-- name    : Formalism.MainNotions.G.TwTie.twU_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:21.372545+00:00
-- url     : https://prove2.me/theorems/3f6d5534-a6fe-5c10-b7be-f2fd3d5c0650
-- title:
--   Tw Tie: tw U of tied
-- statement:
--   The Tw Tie construction uses the tw U of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeMultiplicityLemmas/LatticeMultiplicityCheck/Retype.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeMultiplicityLemmas/LatticeMultiplicityCheck/Retype.lean#L69-L80

import Definitions.hex_e1.hex_0d.Def_Formalism_SharpRestriction_SmoothDesignExistence_SumOverPrimesHypotheses
import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TwTie
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions

theorem Formalism.MainNotions.G.TwTie.twU_of_tied (𝒞 : FamClass) (hV : LatticeMultiplicityComparison) (h : TwistedUnitaryFamilyClosed 𝒞) :
    Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      ∃ LC, WeilJacquetShalikaLaw.CmpV (Fm.ex x hx i).cmp (Fm.X x i) (Fm.ex x hx i).tw (Pk.reW (Fm.Gy x i) LC) ∧ Pk.SysTw (Fm.D x i) (Fm.L x i)
        (Fm.Gx x i) Fm.GK (Fm.X x i) (Pk.reW (Fm.Gy x i) LC) (Fm.ex x hx i).lev (Fm.ex x hx i).errX Fm.cX.err 1 := by sorry
