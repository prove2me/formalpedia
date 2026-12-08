-- Prove2me | solution 1 for Formalism.L2.Col.ColObj.sgExp_eq_famSig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:42:12.131573+00:00
-- url     : https://prove2.me/submissions/6ddbc04f-4b3c-488a-8acd-61dd314d76ce

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_60.hex_5f.Def_Formalism_FormalDegreeBessel_FdegFactorial
import Definitions.hex_3b.hex_d3.Def_Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open Formalism.L2.GlobalTheoryTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type}
namespace Formalism.L2.Col
namespace ColObj
theorem _root_.solution (C : ColObj K I) (u : I) (N : NumDatum) (Cs : Arith.Cst) (Lv : Arith.Lev N) (sd : K)
    (δ : Code N) (h1 : C.supp = Arith.supp N Lv K) (h2 : C.sg u = Arith.sg N Cs Lv sd δ) :
    C.sgExp u = Arith.famSig N Cs Lv sd δ := by
  have hS : C.S = Arith.famS N Lv K := by
    unfold ColObj.S Arith.famS
    rw [Finset.map_eq_image, h1]
    rfl
  unfold ColObj.sgExp Arith.famSig
  rw [hS]
  unfold ColObj.sgExpW Arith.sgExp
  rw [h2]
  rfl
end ColObj
end Formalism.L2.Col
