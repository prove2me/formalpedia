-- Prove2me | Theorems.hex_16.hex_52.Thm_GlobalTheory_TypeOrthogonality_proj_level
-- name    : GlobalTheory.TypeOrthogonality.proj_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:11:32.437296+00:00
-- url     : https://prove2.me/theorems/16526b50-d5bb-5b85-a786-191c45b73326
-- title:
--   Type Orthogonality: proj level
-- statement:
--   The Type Orthogonality construction uses the proj level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L149-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L149-L159

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate NumberField Formalism.L2 ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]
variable (ρ : Representation ℂ (GQ L n) W) (B : (GAf L n → W) →ₗ⋆[ℂ] (GAf L n → W) →ₗ[ℂ] ℂ)
variable {ρ B}

theorem GlobalTheory.TypeOrthogonality.proj_level (hB : Good ρ B) (hfin : ∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ
      {f | f ∈ NG.AFall L n ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}))
    {U : Submodule ℂ (GAf L n → W)} (hU : NG.IsSubrep ρ U) {N : ℕ} (hN : 0 < N) (u : GAf L n → W) :
    ∃ p ∈ U ⊓ fixN L n W N, ∀ w ∈ U ⊓ fixN L n W N, B (u - p) w = 0 := by sorry
