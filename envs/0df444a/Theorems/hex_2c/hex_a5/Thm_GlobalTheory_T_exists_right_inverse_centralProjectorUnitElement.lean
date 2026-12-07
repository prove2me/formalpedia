-- Prove2me | Theorems.hex_2c.hex_a5.Thm_GlobalTheory_T_exists_right_inverse_centralProjectorUnitElement
-- name    : GlobalTheory.T.exists_right_inverse_centralProjectorUnitElement
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:02:46.290895+00:00
-- url     : https://prove2.me/theorems/2ca5756b-30e1-592e-bef0-e63f5fd19a01
-- title:
--   T: exists right inverse central Projector Unit Element
-- statement:
--   The T construction uses the exists right inverse central Projector Unit Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRightInverseCentralProjectorUnitElementStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRightInverseCentralProjectorUnitElementStatement.lean#L9-L10

import Mathlib
import Definitions.hex_cc.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRightInverseCentralProjectorUnitElement
import Mathlib
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UupEqOneOfLeOne
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_d1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterGoodIdempotentCuspidalProduc
import Definitions.hex_75.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRightInverseCentralProjectorUnitElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MeetsGen
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_right_inverse_centralProjectorUnitElement : ∀ {G : Type} [Group G] [Fintype G] (U : Subgroup G) [Fintype U] (ψ : U →* ℂˣ) (e : MonoidAlgebra ℂ G), e * e = e → (∀ a, e * a = a * e) → (∀ χ : G → ℂ, Formalism.L2.NT.IsIrrChar χ → ∑ g, e.coeff g * χ g = χ 1 → ∑ u : U, χ u * (((ψ u)⁻¹ : ℂˣ) : ℂ) ≠ 0) → ∃ v : MonoidAlgebra ℂ G, uElt U (fun u => (((ψ u)⁻¹ : ℂˣ) : ℂ)) e * v = 1 := by sorry
