-- Prove2me | solution 1 for GlobalTheory.DenSumPf.maxConductorExponent_grid_eq_zero_of_good_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:33:42.174195+00:00
-- url     : https://prove2.me/submissions/67838485-9918-4bdc-9760-1f65f1755631

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_ChiGrid_Places_mem_S0_of_sum_eq
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_ChiGrid_S1_mem_OmF
import Theorems.hex_10.hex_b6.Thm_GlobalTheory_ChiGrid_leastSplitAuxiliaryPrimeThetaChain_spec
import Theorems.hex_71.hex_88.Thm_GlobalTheory_FunObj_SqNum_Model_expIn_condF
import Theorems.hex_61.hex_af.Thm_GlobalTheory_FunObj_SqNum_prime_unique
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
open GlobalTheory GlobalTheory.DenSumPf
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum GlobalTheory.SqTop
variable {D : D7} {T : Type} {Lc : LevCh D T}
namespace GlobalTheory.DenSumPf
theorem _root_.solution (P : Places Lc) {l : ℕ} (hl : l.Prime) (h1 : l ≠ D.host.g 0) (h2 : l ≠ D.host.g 1)
    (h3 : l ≠ D.host.pde) (h4 : l ≠ D.host.pde') (h5 : l ≠ q0 D) : a0 (condF P) l = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro _ ⟨v, hv, rfl⟩
  rw [GlobalTheory.FunObj.SqNum.Model.expIn_condF]
  split_ifs with hS
  · exfalso
    rcases P.mem_S0_of_sum_eq.1 hS with rfl | hS1
    · exact h5 (prime_unique hl (leastSplitAuxiliaryPrimeThetaChain_spec D).1 hv P.basePlace_over_qZero)
    · rcases (S1_mem_OmF D).1 hS1 with h | h | h | h
      · exact h1 (prime_unique hl (D.host.g_prime 0) hv h)
      · exact h2 (prime_unique hl (D.host.g_prime 1) hv h)
      · exact h3 (prime_unique hl D.host.pde_prime hv h)
      · exact h4 (prime_unique hl D.host.pde'_prime hv h)
  · exact le_rfl
end GlobalTheory.DenSumPf
