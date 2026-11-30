-- Prove2me | Theorems.hex_1b.hex_4d.Thm_GlobalTheory_KZ_ES_RootGal_exists_orbit_poly
-- name    : GlobalTheory.KZ.ES.RootGal.exists_orbit_poly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:23.153425+00:00
-- url     : https://prove2.me/theorems/1b4d4c9f-7a74-5c5e-90eb-812d6525309f
-- title:
--   Root Gal: exists orbit poly
-- statement:
--   The Root Gal construction uses the exists orbit poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L123-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L123-L182

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.RootGal.exists_orbit_poly (X : Tower Ω ε) (M₀ M : ℕ) (hM : 0 < M) :
    ∃ B : ℕ, ∀ m : ℕ, 0 < m → ∀ f : X.K, Lev X M f → ∃ Q : Polynomial (levF X M₀), Q.Monic ∧ Q.natDegree ≤ B * m ∧
      ∀ y : AlgebraicClosure X.K, Polynomial.aeval y Q = 0 ↔
        ∃ γ ∈ CongruenceSubgroup.Gamma M₀, y ^ m = algebraMap X.K (AlgebraicClosure X.K) (X.sl (ofSL γ) f) := by sorry
