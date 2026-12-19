-- Prove2me | Theorems.hex_16.hex_ee.Thm_UpperTheory_affine_weyl_simple_reflection_coset
-- name    : UpperTheory.affine_weyl_simple_reflection_coset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T03:28:59.508081+00:00
-- url     : https://prove2.me/theorems/16ee5b1a-d37e-57ee-beeb-15b77ef7730b
-- title:
--   Upper Theory: affine weyl simple reflection coset
-- statement:
--   The Upper Theory construction uses the affine weyl simple reflection coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/AffineWeylSimpleReflectionCoset.lean#L350-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/AffineWeylSimpleReflectionCoset.lean#L350-L360

import Mathlib
import Definitions.hex_3a.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryPrimeFunction
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_f3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IwahoriSubgroupDefinitionsAgree
import Definitions.hex_89.hex_f5.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_AffineWeylSimpleReflectionCoset
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_b0.hex_cb.Thm_Formalism_GM_ProgressionMeanBounds_swap
import Theorems.hex_14.hex_ee.Thm_Formalism_L2_Th1_H_TripleData_swap
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_74.hex_59.Thm_GlobalTheory_ChooseForms_Body_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_GLm_ParCoset_doubleCoset
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_SES_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal Matrix

theorem UpperTheory.affine_weyl_simple_reflection_coset :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m : ℕ)
        (w : ExtendedAffineWeyl (m + 1)) (i : Fin m) (κ : GL (Fin (m + 1)) k), κ ∈ iwahori k (m + 1) →
        affineWeylGL k (m + 1) w * κ * permGL k (Equiv.swap i.castSucc i.succ) ∈
            DoubleCoset.doubleCoset (affineWeylGL k (m + 1) w) (iwahori k (m + 1) : Set (GL (Fin (m + 1)) k))
              (iwahori k (m + 1) : Set (GL (Fin (m + 1)) k)) ∨
        affineWeylGL k (m + 1) w * κ * permGL k (Equiv.swap i.castSucc i.succ) ∈
            DoubleCoset.doubleCoset (affineWeylGL k (m + 1) w * permGL k (Equiv.swap i.castSucc i.succ))
              (iwahori k (m + 1) : Set (GL (Fin (m + 1)) k)) (iwahori k (m + 1) : Set (GL (Fin (m + 1)) k)) := by sorry
