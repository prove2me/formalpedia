-- Prove2me | Theorems.hex_35.hex_ed.Thm_GlobalTheory_AdelicU_SelfDual_eq_sum_col
-- name    : GlobalTheory.AdelicU.SelfDual.eq_sum_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:51:15.447408+00:00
-- url     : https://prove2.me/theorems/35edc19e-e238-5176-bb1c-203ec3a3595b
-- title:
--   Self Dual: eq sum col
-- statement:
--   The Self Dual construction uses the eq sum col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L138-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L138-L142

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
omit [NumberField E]
variable {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E} {Φ : Matrix (Fin k) (Fin n) E}

theorem GlobalTheory.AdelicU.SelfDual.eq_sum_col {A : Type} [CommRing A] {S : Matrix (Fin n) (Fin k) A} {Φ : Matrix (Fin k) (Fin n) A}
    (h1 : S * Φ = 1) (y : Fin n → A) : y = ∑ j, (Φ *ᵥ y) j • fun i => S i j := by sorry
