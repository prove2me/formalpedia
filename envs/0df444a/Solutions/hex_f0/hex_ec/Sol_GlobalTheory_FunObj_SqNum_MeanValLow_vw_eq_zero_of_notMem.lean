-- Prove2me | solution 1 for GlobalTheory.FunObj.SqNum.MeanValLow.vw_eq_zero_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:59:10.940827+00:00
-- url     : https://prove2.me/submissions/c7ddb03e-6c8e-4554-8b72-9263335c004e

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactors
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_81.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationNormOverDegreeSmulEqAddValuation
import Definitions.hex_8c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationGeOfIntegralAtPrime
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_SplitFlip_IsUnif_irreducible
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.FunObj.SqNum.MeanValLow
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.FunObj.SqNum.MeanValLow
theorem _root_.solution (w : Formalism.PairingDivisionLocalBalance.Pl K) {a : 𝓞 K} (ha : a ∉ w.asIdeal) : Formalism.DivisionValues.vw w (a : K) = 0 := by
  classical
  have ha0 : (Ideal.span {a} : Ideal (𝓞 K)) ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    rintro rfl
    exact ha w.asIdeal.zero_mem
  unfold Formalism.DivisionValues.vw
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe K _ ha0]
  by_contra h
  have h' : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {a})).factors ≠ 0 := by
    intro h0
    exact h (by rw [h0]; rfl)
  exact ha (Ideal.dvd_span_singleton.1 ((Associates.count_ne_zero_iff_dvd ha0 w.irreducible).1 h'))
end GlobalTheory.FunObj.SqNum.MeanValLow
