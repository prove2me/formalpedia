-- Prove2me | solution 1 for GlobalTheory.T.local_cochains_glue_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T18:11:40.400828+00:00
-- url     : https://prove2.me/submissions/0679cf17-12dd-4410-a691-bf9476d358b5

import Mathlib
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCochainsGlueGlobal
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_82.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCochainsGlueGlobalStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_0c.hex_70.Thm_GlobalTheory_Ord2_TwistTriv_coboundary_of_locTriv
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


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
theorem _root_.solution : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (c : Coef l) (n : ℕ) (S : Finset Pl) (ξ : G ℚ Ω → G ℚ Ω → Qbar l), l ≠ 2 → ContainsAbove S l → Coc2 c n S ξ → (∀ v ∈ S, ∃ B : ValuationSubring Ω, IsPlaceOver B v ∧ Cob2 c n (Dec (F := ℚ) B) ξ) → ∃ u : G ℚ Ω → Qbar l, Continuous u ∧ (∀ s, u s ∈ c.O) ∧ (∀ s, ∀ a ∈ (toGS Ω (S : Set Pl)).ker, Cg n (u (s * a)) (u s)) ∧ ∀ s t, Cg n (ξ s t) (eps l s * u t - u (s * t) + u s) := by
  first | exact @GlobalTheory.Ord2.TwistTriv.coboundary_of_locTriv | exact GlobalTheory.Ord2.TwistTriv.coboundary_of_locTriv | (intros; apply GlobalTheory.Ord2.TwistTriv.coboundary_of_locTriv <;> assumption)
end _root_.GlobalTheory.T
