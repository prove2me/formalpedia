-- Prove2me | Theorems.hex_32.hex_78.Thm_GlobalTheory_Mem_ValAlg_valTw_two_mem
-- name    : GlobalTheory.Mem.ValAlg.valTw_two_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:37.104993+00:00
-- url     : https://prove2.me/theorems/32780c74-f4e9-5935-93fa-5051d37ef034
-- title:
--   Val Alg: val Tw two mem
-- statement:
--   The Val Alg construction uses the val Tw two mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicHeckeCharValuesInNumberField.lean#L121-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicHeckeCharValuesInNumberField.lean#L121-L184

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_b8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevelStatement
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Classical
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ValAlg
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.ValAlg.valTw_two_mem (hL : IsTotallyComplex L) {I : Type} [Fintype I] (φ : I → L →+* ℂ)
    (hφ : Function.Bijective fun i => InfinitePlace.mk (φ i)) (χ : HChar L) (n : I → ℤ) (r : ℤ)
    (hinf : χ.HasInf φ n) (hev : ∀ i, Even (n i - r))
    (S : Finset (HeightOneSpectrum (𝓞 L))) (hS : ∀ v, v ∉ S → χ.UnrAt v)
    (M : IntermediateField ℚ ℂ) (hM : ∀ (f : L →+* ℂ) (x : L), f x ∈ M)
    (hM' : ∀ w ∈ S, ∀ (a : 𝓞 L) (ha : a ≠ 0), a ∉ w.asIdeal → ((χ.locK w (uOf a ha) : ℂˣ) : ℂ) ∈ M)
    (v v' : HeightOneSpectrum (𝓞 L)) (hv : v ∉ S) (hv' : v' ∉ S) (j : ℕ) (a : 𝓞 L)
    (h : Ideal.span {a} = v.asIdeal * v'.asIdeal ^ j) :
    χ.valTw ((r : ℝ) / 2) v * χ.valTw ((r : ℝ) / 2) v' ^ j ∈ M := by sorry
