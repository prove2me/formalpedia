-- Prove2me | Theorems.hex_17.hex_18.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_kernel_valuation_served
-- name    : Formalism.MainNotions.WeilJacquetShalikaLaw.kernel_valuation_served
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:54:18.444251+00:00
-- url     : https://prove2.me/theorems/17183ae9-88b8-5c06-9108-bd4b1aeeffc3
-- title:
--   Weil Jacquet Shalika Law: kernel valuation served
-- statement:
--   The Weil Jacquet Shalika Law construction uses the kernel valuation served property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean#L348-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean#L348-L369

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
variable {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
  {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {sp : ℝ}

theorem Formalism.MainNotions.WeilJacquetShalikaLaw.kernel_valuation_served (W : TwLoc D Y) (hV : CmpV c Dx T W) (hG : TupleLatticeValuation D L X Y K Dx W lev Xe ce sp) (ht : Ties9 D L X Y c)
    (hE : ErrDefs D L Xe lev K ce)
    (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (hExc : ¬ Exc D (D.what₂.places.resChar w)) (μ : D.what₂.Tup) (hUs : DV.Used D μ)
    (hμ : D.what₂.places.resChar w ∉ Dx.Qp μ)
    (x : ((D.fm u).lat 0).V) (hx : c.cmp u w hg x ∈ NP X Y K u w hg) : ColGe T u μ w x (totS X K Xe ce sp u w) := by sorry
