-- Prove2me | Theorems.hex_3b.hex_6a.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_H_of
-- name    : Formalism.MainNotions.G.TopChoiceBounds.bt_H_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:56:28.284966+00:00
-- url     : https://prove2.me/theorems/3b6a0fbe-b4b5-56ab-bff9-6f3b4a744c9b
-- title:
--   Top Choice Bounds: bt H of
-- statement:
--   The Top Choice Bounds construction uses the bt H of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3561-L3757
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3561-L3757

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.G.TopChoiceBounds.bt_H_of (L : SizeData₂ D) (K : Consts) (hK : K.Nonneg) (Ce : ℝ) (hCe : 0 < Ce) (hsz : SizesAt L)
    (hA : ∀ de x : ℝ, 0 < de → de ≤ 1 → 3 ≤ x →
      (goodG' (rG L.sc) de (hG L.sc) x : ℝ) ≤ Ce * Real.log x / de ∧
      (orbitWindowCount (rG L.sc) de (hG L.sc) x : ℝ) ≤ Ce * Real.log x ∧
      (orbitWindowCount (rG L.sc) de (hG L.sc) x : ℝ) ≤ 20 * (goodG' (rG L.sc) de (hG L.sc) x : ℝ) * de ∧
      ∀ (n' : ℕ) (TT : Finset (Fin n')) (L₂ K : ℕ), 3 * goodG' (rG L.sc) de (hG L.sc) x ≤ n' →
        IsGoodOrbit n' TT L₂ K (rG L.sc) de (hG L.sc) x →
        (n' : ℝ) * de / (Ce * Real.log x) ≤ TT.card ∧ (TT.card : ℝ) ≤ 40 * n' * de)
    (hB : ∀ n' : ℕ, L.sc.x ^ (L.sc.eps / 4) ≤ (n' : ℝ) → 3 * Gp L.sc ≤ n')
    (n1 : 48 ≤ L.sc.x ^ (L.sc.eps / 2)) (n2 : 26 * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 2))
    (n3 : Ce * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 24))
    (n4 : (rG L.sc : ℝ) ≤ L.sc.x ^ (L.sc.eps / 2)) (n4' : K.DI ≤ L.sc.x ^ (L.sc.eps / 2))
    (n4'' : K.kappaThresholdTwo ≤ L.sc.x ^ (L.sc.eps / 2)) (n5 : 3 / 2 ≤ L.sc.x ^ (L.sc.eps / 4))
    (n6 : K.La ≤ L.sc.x ^ (1 / 2 : ℝ)) (n6' : Ce * Real.log L.sc.x ≤ L.sc.x ^ (1 / 2 : ℝ))
    (n7 : 120 * (Ce * Real.log L.sc.x) ≤ L.sc.x) (n8 : 37 * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 3))
    (n9 : 3 ≤ L.sc.x) : bt_H D L K Ce (Real.exp (L.sc.x ^ (L.sc.eps / 2))) := by sorry
