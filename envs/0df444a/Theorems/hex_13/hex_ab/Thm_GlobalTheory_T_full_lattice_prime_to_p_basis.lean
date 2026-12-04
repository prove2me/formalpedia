-- Prove2me | Theorems.hex_13.hex_ab.Thm_GlobalTheory_T_full_lattice_prime_to_p_basis
-- name    : GlobalTheory.T.full_lattice_prime_to_p_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:14.425793+00:00
-- url     : https://prove2.me/theorems/13abe54f-2dff-5431-aaa0-123c2a46437a
-- title:
--   T: full lattice prime to p basis
-- statement:
--   The T construction uses the full lattice prime to p basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullLatticePrimeToPBasisStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullLatticePrimeToPBasisStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticePrimeToPBasis
import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticePrimeToPBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.full_lattice_prime_to_p_basis : ∀ (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime] (L : Submodule (𝓞 K) (Fin g → K)), Full L → ∃ (x : Fin g → Fin g → K) (s : ℕ), (∀ i, x i ∈ L) ∧ LinearIndependent K x ∧ ¬ p ∣ s ∧ ∀ v ∈ L, (s : K) • v ∈ Submodule.span (𝓞 K) (Set.range x) := by sorry
