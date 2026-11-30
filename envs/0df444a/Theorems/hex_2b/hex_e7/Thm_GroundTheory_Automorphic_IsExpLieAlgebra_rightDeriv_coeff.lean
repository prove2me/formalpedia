-- Prove2me | Theorems.hex_2b.hex_e7.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_rightDeriv_coeff
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.rightDeriv_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:46:15.562132+00:00
-- url     : https://prove2.me/theorems/2be7203a-26eb-5061-bdb7-83cbff7a707c
-- title:
--   Is Exp Lie Algebra: right Deriv coeff
-- statement:
--   The Is Exp Lie Algebra construction uses the right Deriv coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L25-L39

import Mathlib
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Filter Topology Polynomial
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.rightDeriv_coeff {v : E} (hv : h.IsSmoothVector π v) (ℓ : E →L[ℂ] ℂ) (X : 𝔤) :
    h.rightDeriv X (fun g : G => ℓ (π g v)) = fun g => ℓ (π g (h.derivOp π X v)) := by sorry
