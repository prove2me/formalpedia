-- Prove2me | Theorems.hex_24.hex_c5.Thm_GlobalTheory_UnApprox_tendsto_abv
-- name    : GlobalTheory.UnApprox.tendsto_abv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:37:35.942053+00:00
-- url     : https://prove2.me/theorems/24c50c45-6150-5dbf-8b3e-b6cf026f4632
-- title:
--   Un Approx: tendsto abv
-- statement:
--   The Un Approx construction uses the tendsto abv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L183-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean#L183-L197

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

theorem GlobalTheory.UnApprox.tendsto_abv {v : HeightOneSpectrum (𝓞 E)} {a : 𝓞 E} (ha : a ∈ v.asIdeal) (x : ℕ → 𝓞 E) :
    Tendsto (fun k => NumberField.HeightOneSpectrum.adicAbv E v ((x k * a ^ k : 𝓞 E) : E)) atTop (𝓝 0) := by sorry
