-- Prove2me | solution 1 for GlobalTheory.T.forall_ad_invariant_eq_zero_of_isIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T11:55:10.136845+00:00
-- url     : https://prove2.me/submissions/d525d3ac-aad7-4f60-92a8-3d2707333d50

import Mathlib
import Definitions.hex_f6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2AdjointNoInvariantOfIrreducible
import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_29.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordConjOfCoord
import Definitions.hex_3e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2AdjointNoInvariantOfIrreducibleStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_dd.hex_16.Thm_GlobalTheory_ad_invariant_eq_zero_of_isIrr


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
open GlobalTheory.Sl2Ad
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin 2) K), IsIrr ρ → ∀ v : Fin 3 → K, (∀ g, ad (ρ g) *ᵥ v = v) → v = 0 := by
  first | exact @GlobalTheory.ad_invariant_eq_zero_of_isIrr | exact GlobalTheory.ad_invariant_eq_zero_of_isIrr | (intros; apply GlobalTheory.ad_invariant_eq_zero_of_isIrr <;> assumption)
end _root_.GlobalTheory.T
