-- Prove2me | Theorems.hex_35.hex_ad.Thm_GlobalTheory_SobolevRep_exists_rep
-- name    : GlobalTheory.SobolevRep.exists_rep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T03:14:40.375141+00:00
-- url     : https://prove2.me/theorems/35ad909a-e7d3-4f49-a207-bf179aa34464
-- title:
--   Sobolev Rep: exists rep
-- statement:
--   The Sobolev Rep construction uses the exists rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSobolevRepresentationProdExp.lean#L95-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSobolevRepresentationProdExp.lean#L95-L127

import Mathlib
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_81.hex_56.Def_GroundTheory_AutomorphicForms_HarishChandraInvariance_Compact
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_16.hex_b9.Def_GroundTheory_AutomorphicForms_GKModules_ParametricIntegral
import Definitions.hex_32.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivExpGLineEqRightDerivPowStatement
import Definitions.hex_43.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueAtZeroEqSumIntegralKernelIteratedDerivStatement
import Definitions.hex_36.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSobolevRepresentationProdExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic
open scoped ContDiff
open GlobalTheory
open GlobalTheory.SobolevRep
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)

theorem GlobalTheory.SobolevRep.exists_rep {ε : ℝ} (hε : 0 < ε) : ∀ (n : ℕ) (X : Fin n → 𝔤),
    ∃ (N : ℕ) (l : Fin N → List 𝔤) (κ : Fin N → (Fin n → ℝ) → ℂ),
      (∀ i, Continuous (κ i) ∧ tsupport (κ i) ⊆ Metric.closedBall 0 ε) ∧
      ∀ f : G → ℂ, h.IsSmoothFun f → ∀ g,
        f g = ∑ i, ∫ t, κ i t * (l i).foldr h.rightDeriv f (g * h.prodExp X t)
  := by sorry
