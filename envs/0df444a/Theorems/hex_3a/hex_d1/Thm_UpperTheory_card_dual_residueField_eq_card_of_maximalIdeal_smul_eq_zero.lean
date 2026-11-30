-- Prove2me | Theorems.hex_3a.hex_d1.Thm_UpperTheory_card_dual_residueField_eq_card_of_maximalIdeal_smul_eq_zero
-- name    : UpperTheory.card_dual_residueField_eq_card_of_maximalIdeal_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:13.069203+00:00
-- url     : https://prove2.me/theorems/3ad1db78-dac6-5744-854d-3ca65349c200
-- title:
--   Upper Theory: card dual residue Field eq card of maximal Ideal smul eq zero
-- statement:
--   The Upper Theory construction uses the card dual residue Field eq card of maximal Ideal smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/CardDualResidueFieldEqCardOfMaximalIdealSmulEqZe.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/CardDualResidueFieldEqCardOfMaximalIdealSmulEqZe.lean#L8-L19

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Definitions.hex_3f.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CardDualResidueFieldEqCardOfMaximalIdealSmulEqZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.card_dual_residueField_eq_card_of_maximalIdeal_smul_eq_zero :
    ∀ {O N : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] [AddCommGroup N] [Module O N] [Finite N], (∀ a ∈ maximalIdeal O, ∀ x : N, a • x = 0) → Nat.card (N →ₗ[O] ResidueField O) = Nat.card N := by sorry
