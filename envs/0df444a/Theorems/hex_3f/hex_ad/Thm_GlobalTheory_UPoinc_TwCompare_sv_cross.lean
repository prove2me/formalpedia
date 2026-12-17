-- Prove2me | Theorems.hex_3f.hex_ad.Thm_GlobalTheory_UPoinc_TwCompare_sv_cross
-- name    : GlobalTheory.UPoinc.TwCompare.sv_cross
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:12:43.84982+00:00
-- url     : https://prove2.me/theorems/3fad1063-bdc0-558f-b44b-571d838f4250
-- title:
--   Tw Compare: sv cross
-- statement:
--   The Tw Compare construction uses the sv cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueEqRootMulThetaOperatorValue.lean#L151-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueEqRootMulThetaOperatorValue.lean#L151-L167

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermute
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueEqRootMulThetaOperatorValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.TwCompare
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam

theorem GlobalTheory.UPoinc.TwCompare.sv_cross {K : Type} [Field K] (P : PolAV (Sp K)) (θ θ' : LB.Sec (LPow P.A P.L 1 (baseOver (Sp K))))
    (p q : baseOver (Sp K) ⟶ P.A) (z : (baseOver (Sp K)).left) {J} (hJ : Good P.L z J) :
    VVRank.sv P.A θ (ptSecT P.A p).left z J * VVRank.sv P.A θ' (ptSecT P.A q).left z J =
      VVRank.sv P.A θ' (ptSecT P.A p).left z J * VVRank.sv P.A θ (ptSecT P.A q).left z J := by sorry
