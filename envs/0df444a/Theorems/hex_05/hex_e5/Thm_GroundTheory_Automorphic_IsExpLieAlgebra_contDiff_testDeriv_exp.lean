-- Prove2me | Theorems.hex_05.hex_e5.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_contDiff_testDeriv_exp
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.contDiff_testDeriv_exp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:45.702451+00:00
-- url     : https://prove2.me/theorems/05e55bcd-31a1-523f-aefb-d2b3a8b7e96c
-- title:
--   Is Exp Lie Algebra: cont Diff test Deriv exp
-- statement:
--   The Is Exp Lie Algebra construction uses the cont Diff test Deriv exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L111-L115

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory NormedSpace Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.contDiff_testDeriv_exp {f : G → ℂ} (hf : h.IsTestFunction f) (X : 𝔤) (g₀ : G) :
    ContDiff ℝ ∞ (fun q : ℝ × 𝔤 => f (h.expG (-(q.1 • X)) * (g₀ * h.expG q.2))) := by sorry
