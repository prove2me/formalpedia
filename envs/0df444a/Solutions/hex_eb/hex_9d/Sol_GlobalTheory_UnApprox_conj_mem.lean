-- Prove2me | solution 1 for GlobalTheory.UnApprox.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:55:58.714012+00:00
-- url     : https://prove2.me/submissions/414786c0-84be-4443-a95f-3116a3cd0f99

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
variable [IsCMField E]
namespace GlobalTheory.UnApprox
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} {b : 𝓞 E} (hb : b ∈ conjI 𝔪) :
    IsCMField.ringOfIntegersComplexConj E b ∈ 𝔪 := by
  have hle : conjI 𝔪 ≤ 𝔪.comap (IsCMField.ringOfIntegersComplexConj E) := by
    unfold conjI
    rw [Ideal.span_le]
    rintro a ⟨b', hb', hab⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    convert hb' using 1
    apply RingOfIntegers.ext
    rw [IsCMField.coe_ringOfIntegersComplexConj, hab]
    exact IsCMField.complexConj_apply_apply _ _
  exact hle hb
end GlobalTheory.UnApprox
