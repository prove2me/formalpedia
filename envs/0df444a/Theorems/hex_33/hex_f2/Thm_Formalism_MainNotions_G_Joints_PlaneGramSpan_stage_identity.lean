-- Prove2me | Theorems.hex_33.hex_f2.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_stage_identity
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.stage_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:53.572005+00:00
-- url     : https://prove2.me/theorems/33f2abd3-5fff-52d2-b4b1-3ea639e543bf
-- title:
--   Plane Gram Span: stage identity
-- statement:
--   The Plane Gram Span construction uses the stage identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L292-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L292-L307

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.stage_identity {N r : ℕ} [NeZero r] {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d)
    (i : Fin (N + 1)) :
    P.mu i (lastIdx r) = ∑ c ∈ colRange P.mu, ((if 1 ≤ c ∧ colH (P.mu i) c = r then (1 : ℤ) else 0) -
      (if c ≤ 0 ∧ colH (P.mu i) c < r then (1 : ℤ) else 0)) := by sorry
