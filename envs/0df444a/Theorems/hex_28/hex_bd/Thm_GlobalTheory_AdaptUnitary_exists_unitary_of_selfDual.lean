-- Prove2me | Theorems.hex_28.hex_bd.Thm_GlobalTheory_AdaptUnitary_exists_unitary_of_selfDual
-- name    : GlobalTheory.AdaptUnitary.exists_unitary_of_selfDual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:46:44.694909+00:00
-- url     : https://prove2.me/theorems/28bdb9ec-d318-5945-93fb-c5d153c5dca6
-- title:
--   Adapt Unitary: exists unitary of self Dual
-- statement:
--   The Adapt Unitary construction uses the exists unitary of self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsUnitaryOfSelfDual.lean#L55-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsUnitaryOfSelfDual.lean#L55-L91

import Mathlib
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUnitaryOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdaptUnitary
open NumberField IsDedekindDomain
open scoped Matrix
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.GenusSelfDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.AdaptUnitary.exists_unitary_of_selfDual [Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)] {Λ : Lat E n}
    (hΛ : Λ.SelfDual) {m : ℕ} (hm : m ≠ 0) :
    ∃ γ : Matrix (Fin n) (Fin n) E, (γ.map cc)ᵀ * γ = 1 ∧
      (∀ x ∈ Λ.L, ∃ k : ℕ, k.Coprime m ∧ k • (γ.map cc)ᵀ *ᵥ x ∈ stdMod E n) ∧
      ∀ y ∈ stdMod E n, ∃ k : ℕ, k.Coprime m ∧ k • γ *ᵥ y ∈ Λ.L := by sorry
