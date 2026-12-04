-- Prove2me | Theorems.hex_16.hex_f3.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_analyticAt_coeff
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.analyticAt_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:10.53417+00:00
-- url     : https://prove2.me/theorems/16f3da36-6724-543c-9857-a3882d7d3ef9
-- title:
--   Is Exp Lie Algebra: analytic At coeff
-- statement:
--   The Is Exp Lie Algebra construction uses the analytic At coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L108-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L108-L120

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

theorem GroundTheory.Automorphic.IsExpLieAlgebra.analyticAt_coeff {ι : Type*} [Fintype ι] (bL : Module.Basis ι ℝ h.lieSubalgebra) {P : ℂ[X]}
    (hP : P.Monic) {v : h.smoothVectors π} (hv : aeval (h.uAction π (h.laplacianElt bL)) P v = 0)
    (ℓ : E →L[ℂ] ℂ) (g : G) : AnalyticAt ℝ (fun Y : 𝔤 => ℓ (π (g * h.expG Y) v)) 0 := by sorry
