-- Prove2me | Theorems.hex_07.hex_55.Thm_OAI_DukePrimeDegree_cyclicHeckeFactor_order_conjugation
-- name    : OAI.DukePrimeDegree.cyclicHeckeFactor_order_conjugation
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-13T06:56:01.957778+00:00
-- url     : https://prove2.me/theorems/0755ff05-06e4-4f96-ad98-c5394e5e197f
-- title:
--   OAI.DukePrimeDegree.cyclicHeckeFactor_order_conjugation: intermediate lemma from OpenAI, Equidistribution of Prime-Degree Torus Packets with Arbitrary Local Type
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.DukePrimeDegree.prime_degree_packet_measure_equidistribution_unconditional` and `OAI.DukePrimeDegree.prime_degree_packet_measures_tendsto_haar_unconditional`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Equidistribution of Prime-Degree Torus Packets with Arbitrary Local Type*, OpenAI Math Release, September 24, 2026, result family 15, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.DukePrimeDegree.cyclicHeckeFactor_order_conjugation` of [lean/OAI/NumberTheory/DukePrimeDegree/Arithmetic/CyclicRealCharacters.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/DukePrimeDegree/Arithmetic/CyclicRealCharacters.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.DukePrimeDegree`, with `open scoped NumberField BigOperators Classical`, `open Module`, `open PrimeDegreePackets PrimeDegreePackets.GaloisIdealCharacter`):
--
--   ```lean
--   theorem cyclicHeckeFactor_order_conjugation
--       [NumberField.IsTotallyReal F] {d N : ℕ} [NeZero N]
--       (σ : OrderedEmbeddings (d + 1) F) (hn : finrank ℚ F = d + 1)
--       (ψ : ((E ≃ₐ[F] E) →* ℂˣ) → EvenRayCharacter F N)
--       (hid : ∀ χ, (ψ χ).idealHom = idealHom F E χ)
--       (hψ : ∀ χ, χ ≠ 1 → (ψ χ).IsNonprincipal)
--       (χ : (E ≃ₐ[F] E) →* ℂˣ) (β : ℝ) :
--       meromorphicOrderAt (cyclicHeckeFactor σ hn ψ (conjugateLinearCharacter χ))
--           (β : ℂ) =
--         meromorphicOrderAt (cyclicHeckeFactor σ hn ψ χ) (β : ℂ)
--   ```
--
--   **Definitions.** The statement is written with `OAI.PrimeDegreePackets.EvenRayCharacter` and `OAI.PrimeDegreePackets.GaloisIdealCharacter.idealHom` (definitions bundle `OAIQ244Duke011` of this split); `OAI.DukePrimeDegree.conjugateLinearCharacter` (definitions bundle `OAIQ244Duke012` of this split); `OAI.PrimeDegreePackets.EvenRayCharacter.IsNonprincipal` (definitions bundle `OAIQ244Duke022` of this split); `OAI.DukePrimeDegree.cyclicHeckeFactor` (definitions bundle `OAIQ244Duke044` of this split); `OAI.PrimeDegreePackets.OrderedEmbeddings` (the published bundle `Def_DukePrimeDegree`).
--
--   **Used by.** The proof of `OAI.DukePrimeDegree.exists_real_character_of_simple_zeta` of this split imports it.
-- source:
--   OpenAI, Equidistribution of Prime-Degree Torus Packets with Arbitrary Local Type, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 15; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Equidistribution-of-Prime-Degree-Torus-Packets-with-Arbitrary-Local-Type-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/DukePrimeDegree/Arithmetic/CyclicRealCharacters.lean (declaration OAI.DukePrimeDegree.cyclicHeckeFactor_order_conjugation)

import Mathlib
import Definitions.hex_cf.hex_53.Def_DukePrimeDegree
import Definitions.hex_0f.hex_02.Def_OAIQ244Duke044

section

attribute [-instance] _root_.GlobalClassFieldTheory.ClassFieldAxiom.finitePlaceAdicCompletion_charZero _root_.GlobalClassFieldTheory.ClassFieldAxiom.finitePlaceAdicCompletion_residueFinite _root_.GlobalClassFieldTheory.Reciprocity.rationalSeparableClosureAlgebra _root_.GlobalClassFieldTheory.Reciprocity.rationalSeparableClosure_isGalois _root_.GlobalClassFieldTheory.Reciprocity.rationalSeparableClosure_isNormal _root_.KummerTheory.ProfiniteUnitDecomposition.Internal.primeFact _root_.LocalFieldTheory.Padic.padicIsNonarchimedeanLocalField _root_.LocalFieldTheory.finite_powMonoidHom_ker_prod _root_.LocalFieldTheory.finite_powMonoidHom_ker_units _root_.LocalFieldTheory.finite_powMonoidHom_rangeQuotient_prod _root_.QuotientGroup.Subgroup.Normal.connectedComponentOfOne _root_.RamificationTheory.Field.absoluteGaloisGroup.absoluteGaloisGroupMulSemiringActionAlgebraicClosure _root_.RamificationTheory.Field.absoluteGaloisGroup.fixingSubgroup_normal_of_normal _root_.RamificationTheory.Field.absoluteGaloisGroup.normal_fieldRangeOfExtension _root_.RamificationTheory.HilbertRamification.ValuationSubring.selectedResidueField.instAlgebra _root_.RelativeIdeleGroup.baseAdeleRingNontrivial _root_.ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotModule _root_.ValuationTheory.DiscreteValuationField.DVF.valuationSubring.commRing _root_.ValuationTheory.ValuationSubring.charP _root_.LocalClassFieldTheory.absoluteGaloisGroupT2 _root_.LocalClassFieldTheory.finiteFieldRingCharPrime _root_.LocalClassFieldTheory.finiteResidueBaseRingCharPrime _root_.LocalClassFieldTheory.residueAlgebraicClosureGaloisT2 _root_.LocalClassFieldTheory.residueAlgebraicClosureIsAlgClosure _root_.LocalClassFieldTheory.residueAlgebraicClosureIsGalois _root_.LocalClassFieldTheory.comparisonIntegerRingIsIntegralClosure _root_.AlgebraicNumberTheory.Valuations.finiteWithAbsAlgebraIsAlgebraic _root_.AbsoluteValue.ostrowski_withAbsCharZero _root_.AbsoluteValue.withAbsAlgebra_isAlgebraic _root_.adicCompletionProperSpace _root_.chosenFinitePlaceBaseNontriviallyNormedField _root_.finiteLocalUnitsOpen _root_.infiniteAdeleRingT2Space _root_.relativeAdeleRingIntermediateAlgebra _root_.relativeAdeleRingTopIntermediateAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped NumberField BigOperators Classical
open Module

namespace DukePrimeDegree

open PrimeDegreePackets PrimeDegreePackets.GaloisIdealCharacter
  PrimeDegreePackets.HeckeMellin

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
variable [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

theorem cyclicHeckeFactor_order_conjugation
    [NumberField.IsTotallyReal F] {d N : ℕ} [NeZero N]
    (σ : OrderedEmbeddings (d + 1) F) (hn : finrank ℚ F = d + 1)
    (ψ : ((E ≃ₐ[F] E) →* ℂˣ) → EvenRayCharacter F N)
    (hid : ∀ χ, (ψ χ).idealHom = idealHom F E χ)
    (hψ : ∀ χ, χ ≠ 1 → (ψ χ).IsNonprincipal)
    (χ : (E ≃ₐ[F] E) →* ℂˣ) (β : ℝ) :
    meromorphicOrderAt (cyclicHeckeFactor σ hn ψ (conjugateLinearCharacter χ))
        (β : ℂ) =
      meromorphicOrderAt (cyclicHeckeFactor σ hn ψ χ) (β : ℂ) := by
  sorry

end DukePrimeDegree

end

end OAI
end
