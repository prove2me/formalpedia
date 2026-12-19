-- Prove2me | solution 1 for GlobalTheory.T.exists_ker_rep_cyclotomic_ne_one_normalForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T06:47:49.070274+00:00
-- url     : https://prove2.me/submissions/e6e300e9-92a7-47ee-ac25-36a61a54bd9d

import Mathlib
import Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKerRepCyclotomicNeOneNormalForm
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_fe.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKerRepCyclotomicNeOneNormalFormStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_Ord2_exists_ker_eps_ne_one
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∃ z ∈ W.ker, eps l z ≠ 1 := by
  first | exact @GlobalTheory.Ord2.exists_ker_eps_ne_one | exact GlobalTheory.Ord2.exists_ker_eps_ne_one | (intros; apply GlobalTheory.Ord2.exists_ker_eps_ne_one <;> assumption)
end _root_.GlobalTheory.T
