-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.first_length_le_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:37.170617+00:00
-- url     : https://prove2.me/submissions/aa102ea4-0eb1-4b16-b331-492b9b17b463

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
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (D : D7) (s : Scale) {p : ℕ} (hp : p.Prime) (hc : IsResidueClassZero D p) : L1 D s p ≤ L2 D s := by
  unfold L2
  have hb : BddAbove {l | ∃ p : ℕ, p.Prime ∧ D.host.cls p = PrimeClass.inertClass ∧ l = L1 D s p} := by
    refine ⟨⌈|Real.log (((D.R.k : ℝ) * s.x ^ Scale.A) ^ 4)| / Real.log 2⌉₊, ?_⟩
    rintro l ⟨q, hq, _, rfl⟩
    unfold L1
    apply Nat.ceil_mono
    unfold Real.logb
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hq2 : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq.two_le)
    calc Real.log (((D.R.k : ℝ) * s.x ^ Scale.A) ^ 4) / Real.log q
        ≤ |Real.log (((D.R.k : ℝ) * s.x ^ Scale.A) ^ 4)| / Real.log q := by
          gcongr
          exact le_abs_self _
      _ ≤ _ := by gcongr
  have := le_csSup hb (show L1 D s p ∈ _ from ⟨p, hp, hc, rfl⟩)
  omega
end Formalism.MainNotions.G.TopChoiceBounds
