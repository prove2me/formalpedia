-- Prove2me | Theorems.hex_30.hex_57.Thm_GlobalTheory_NormFnField_stalkIso_germ_app
-- name    : GlobalTheory.NormFnField.stalkIso_germ_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:45:50.672851+00:00
-- url     : https://prove2.me/theorems/30575ac1-cb7b-5e66-a064-4fc6ff0a9bcc
-- title:
--   Norm Fn Field: stalk Iso germ app
-- statement:
--   The Norm Fn Field construction uses the stalk Iso germ app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointMorphismFactorization.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointMorphismFactorization.lean#L13-L29

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_78.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointMorphismFactorization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormFnField
variable {Z : Scheme.{0}} [IsIntegral Z] {K : Type} [Field K] [Algebra Z.functionField K]

theorem GlobalTheory.NormFnField.stalkIso_germ_app (g : Spec (CommRingCat.of K) ⟶ Z)
    (hg : g = Spec.map (CommRingCat.ofHom (algebraMap Z.functionField K)) ≫
      Z.fromSpecStalk (genericPoint Z))
    (U : Z.Opens) (hU : g (IsLocalRing.closedPoint K) ∈ U) (a : Γ(Z, U)) :
    (stalkClosedPointIso (CommRingCat.of K)).hom
        ((Spec (CommRingCat.of K)).presheaf.germ (g ⁻¹ᵁ U) (IsLocalRing.closedPoint K) hU
          (g.app U a)) =
      algebraMap Z.functionField K
        (Z.presheaf.germ U (genericPoint Z) ((genericPoint_specializes _).mem_open U.isOpen hU) a) := by sorry
