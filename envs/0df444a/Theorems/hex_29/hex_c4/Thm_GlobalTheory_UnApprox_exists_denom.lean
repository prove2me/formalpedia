-- Prove2me | Theorems.hex_29.hex_c4.Thm_GlobalTheory_UnApprox_exists_denom
-- name    : GlobalTheory.UnApprox.exists_denom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:37:36.821574+00:00
-- url     : https://prove2.me/theorems/29c4ade2-0c95-5795-8710-4bdfdde24cb7
-- title:
--   Un Approx: exists denom
-- statement:
--   The Un Approx construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L228-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L228-L258

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.UnApprox.exists_denom {J : Type} [Fintype J] {𝔪 : Ideal (𝓞 E)} (h𝔪 : 𝔪 ≠ ⊥) (y : J → E)
    (hy : ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ 𝔪 → ∀ i, NumberField.HeightOneSpectrum.adicAbv E v (y i) ≤ 1) :
    ∃ s : 𝓞 E, IsCoprime (Ideal.span {s}) 𝔪 ∧ ∀ i, ∃ b : 𝓞 E, (s : E) * y i = (b : E) := by sorry
