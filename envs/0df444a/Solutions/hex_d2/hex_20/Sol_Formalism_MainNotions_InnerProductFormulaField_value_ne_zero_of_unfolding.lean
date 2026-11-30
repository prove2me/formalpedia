-- Prove2me | solution 1 for Formalism.MainNotions.InnerProductFormulaField.value_ne_zero_of_unfolding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:29:36.730829+00:00
-- url     : https://prove2.me/submissions/4b898b62-a1cc-4529-8764-a35d15b0b935

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Theorems.hex_80.hex_bb.Thm_Formalism_MainNotions_InnerProductFormulaField_term_of_unf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InnerProductFormulaField
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Finset MeasureTheory
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (Z : DivX D) (T : ThetaX D) (A : TH.ProvA) (X : Loc D)
variable {D} {T}
attribute [instance] LocC.acVc LocC.moVc LocC.acVD LocC.moVD
namespace Formalism.MainNotions.InnerProductFormulaField
theorem _root_.solution {Y : Formalism.MainNotions.ZetaProductPairs.Loc D T} (h8 : NonzeroBesselPeriodChain D T) (hP : ParametersPolynomiallyBounded T) (hU : UnfoldingAnyLevel Y) : PeriodNonvanishingOnImage Y := fun u =>
  let ⟨_, _, d0, _, h, _⟩ := term_of_unf h8 hP hU u
  ⟨d0, h⟩
end Formalism.MainNotions.InnerProductFormulaField
