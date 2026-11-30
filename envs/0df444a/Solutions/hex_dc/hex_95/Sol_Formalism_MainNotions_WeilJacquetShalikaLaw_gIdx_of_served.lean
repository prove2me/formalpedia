-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.gIdx_of_served
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:19:41.166297+00:00
-- url     : https://prove2.me/submissions/f7e1127b-91f3-46da-8910-1b9665da7d89

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_28.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_DvdCondNIffCls
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.WeilJacquetShalikaLaw
theorem _root_.solution {X : Inst D L} {K : Consts}
    (hC : ∀ (u : D.what₂.Word) (p : ℕ), Cand D L K p → p ≠ (D.mem u).A.T → GIdx D.host (D.mem u).A.T p)
    (u : D.what₂.Word) (w : D.what₂.places.Pl) (hw : D.what₂.places.resChar w ≠ (D.mem u).A.T)
    (hVV : VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅) :
    GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) := by
  apply hC u _ _ hw
  unfold VV at hVV
  split_ifs at hVV with h1
  · exact h1.1
  · exact absurd rfl hVV
end Formalism.MainNotions.WeilJacquetShalikaLaw
