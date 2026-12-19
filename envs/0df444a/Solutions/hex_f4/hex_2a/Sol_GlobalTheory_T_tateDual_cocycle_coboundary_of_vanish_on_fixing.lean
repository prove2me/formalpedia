-- Prove2me | solution 1 for GlobalTheory.T.tateDual_cocycle_coboundary_of_vanish_on_fixing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T06:53:46.295339+00:00
-- url     : https://prove2.me/submissions/47592ee3-8876-41b6-9841-ae3bcd4786d5

import Mathlib
import Definitions.hex_93.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDualCocycleCoboundaryOfVanishOnFixing
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDualCocycleCoboundaryOfVanishOnFixingStatement
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_da.hex_8c.Thm_GlobalTheory_Ord2_h1dual_of_vanish_fix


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∀ z ∈ Z1 (Loc.colRep (dual1 W)), (∀ g ∈ N0g W, z g = 0) → z ∈ ReciprocityTheory.Gal.B1 (Loc.colRep (dual1 W)) := by
  first | exact @GlobalTheory.Ord2.h1dual_of_vanish_fix | exact GlobalTheory.Ord2.h1dual_of_vanish_fix | (intros; apply GlobalTheory.Ord2.h1dual_of_vanish_fix <;> assumption)
end _root_.GlobalTheory.T
