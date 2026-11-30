-- Prove2me | Theorems.hex_1d.hex_b8.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_colH_onePath
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.colH_onePath
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:42:25.861591+00:00
-- url     : https://prove2.me/theorems/1db84daa-ae2a-5bbe-b46f-d4be7cf4ca7c
-- title:
--   Plane Gram Span: col H one Path
-- statement:
--   The Plane Gram Span construction uses the col H one Path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L106-L110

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

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.colH_onePath {n N : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath n N LL d) (c : ℤ)
    (i : Fin (N + 1)) (c' : ℤ) :
    colH ((onePath P c).mu i) c' = if c' + (if 1 ≤ c then 0 else 1) ≤ 0 then n
      else if c' + (if 1 ≤ c then 0 else 1) = 1 then colH (P.mu i) c else 0 := by sorry
