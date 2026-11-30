-- Prove2me | solution 1 for Formalism.L2.SG.Count.countData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:48.174058+00:00
-- url     : https://prove2.me/submissions/6831acce-58a8-4f79-9d67-d5da8f993fc3

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG
namespace Formalism.L2.SG.Count
theorem _root_.solution (B : RowsAut) (hDS : ∀ v, IsDS (B.I.ε v) (B.lam v) (B.σ v))
    (hw : ∀ v, IsLowUnit (B.I.ε v) (B.lam v) (B.σ v) (B.w v)) :
    CountData B.I B.lam B.σ B.w B.σs B.tens B.μf B.fund B.R B.e B.Re :=
  ⟨hDS, hw, B.tens_spec, B.haar, B.fund_spec, B.R_spec, B.Re_spec⟩
end Formalism.L2.SG.Count
