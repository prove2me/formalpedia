-- Prove2me | Theorems.hex_0c.hex_8a.Thm_Formalism_MainNotions_G_GLWeightTheory_frame_evaluation_comp_change
-- name    : Formalism.MainNotions.G.GLWeightTheory.frame_evaluation_comp_change
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:39:11.644324+00:00
-- url     : https://prove2.me/theorems/0c8ab464-6384-4863-b1b8-edfa46b0487d
-- title:
--   GLWeight Theory: frame evaluation comp change
-- statement:
--   The GLWeight Theory construction uses the frame evaluation comp change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L50-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L50-L80

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.frame_evaluation_comp_change {R : Type} [CommRing R] {ι : Type} {r : ℕ} (LL : Letters ι) (S : Set ι) {k1 : Type}
    [CommRing k1] (ph : MvPolynomial (ι × Fin r) R →+* k1) (g0 g0inv : Matrix (Fin r) (Fin r) k1)
    (h : g0 * g0inv = 1) :
    (frameCoordinateEvaluation LL S ph g0 g0inv).comp (eBeta LL S (ph.comp C) g0 g0inv) = ph := by sorry
