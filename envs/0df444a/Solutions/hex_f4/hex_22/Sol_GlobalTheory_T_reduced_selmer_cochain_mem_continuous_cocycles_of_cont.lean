-- Prove2me | solution 1 for GlobalTheory.T.reduced_selmer_cochain_mem_continuous_cocycles_of_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:27:39.072671+00:00
-- url     : https://prove2.me/submissions/99b4f29f-6fdd-437a-8235-137f14ff419f

import Mathlib
import Definitions.hex_ef.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedSelmerCochainMemContinuousCocyclesOfCont
import Mathlib
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResPlaneSmulEqZero
import Definitions.hex_d3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedSelmerCochainMemContinuousCocyclesOfContStatement
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_42.hex_bd.Thm_GlobalTheory_Ord2_descS_resCoc_mem_z1_of_continuous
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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l) (c : Coef l) (hO : ∀ s i j, mat W s i j ∈ c.O) (hN : ∀ a ∈ (toGS Ω (S : Set Pl)).ker, W a = 1), Continuous W → ∀ z ∈ divSelCoc c W S A, ∀ y : Fin 2 → Qbar l, VecE c y → (∀ s i, (l : Qbar l) * z s i - (mat W s *ᵥ y - y) i ∈ c.O) → descS S (resCoc c W z y) ∈ Z1 (resRep c W hO S hN) := by
  first | exact @GlobalTheory.Ord2.descS_resCoc_mem_z1_of_continuous | exact GlobalTheory.Ord2.descS_resCoc_mem_z1_of_continuous | (intros; apply GlobalTheory.Ord2.descS_resCoc_mem_z1_of_continuous <;> assumption)
end _root_.GlobalTheory.T
