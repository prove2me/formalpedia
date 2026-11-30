-- Prove2me | Theorems.hex_42.hex_ad.Thm_GlobalTheory_T_nonzeroSquaresModPrime_mul_perm_up_to_sign
-- name    : GlobalTheory.T.nonzeroSquaresModPrime_mul_perm_up_to_sign
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:44:28.856213+00:00
-- url     : https://prove2.me/theorems/42ad431c-2584-52fa-9ca0-5d4b0e7af315
-- title:
--   T: nonzero Squares Mod Prime mul perm up to sign
-- statement:
--   The T construction uses the nonzero Squares Mod Prime mul perm up to sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroSquaresModPrimeMulPermUpToSignStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroSquaresModPrimeMulPermUpToSignStatement.lean#L10-L11

import Mathlib
import Definitions.hex_3c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroSquaresModPrimeMulPermUpToSign
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_50.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroSquaresModPrimeMulPermUpToSignStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonzeroSquaresModPrime_mul_perm_up_to_sign : ∀ (p c : ℕ), p.Prime → p % 4 = 3 → ¬ p ∣ c → ∃ (e : Sq p ≃ Sq p) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ k : Sq p, (p : ℤ) ∣ (((k.1 : ℕ) : ℤ) * c - ε * (((e k).1 : ℕ) : ℤ)) := by sorry
