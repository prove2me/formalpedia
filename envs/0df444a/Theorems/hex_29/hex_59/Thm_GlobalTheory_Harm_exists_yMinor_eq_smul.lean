-- Prove2me | Theorems.hex_29.hex_59.Thm_GlobalTheory_Harm_exists_yMinor_eq_smul
-- name    : GlobalTheory.Harm.exists_yMinor_eq_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:02:14.57365+00:00
-- url     : https://prove2.me/theorems/2959c28c-8a42-4cea-b38e-090c50f875ba
-- title:
--   Harm: exists y Minor eq smul
-- statement:
--   The Harm construction uses the exists y Minor eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L193-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L193-L197

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T κ : Type*} {p q : ℕ} [Fintype κ]

theorem GlobalTheory.Harm.exists_yMinor_eq_smul (t : T) (i : Fin q) {φ φ' : Fin q → κ → R}
    (h : ∀ b, φ b ∈ Submodule.span R (φ' '' Set.Iic b)) :
    ∃ r : R, (yMinor t i φ : Poly R T p q κ) = r • yMinor t i φ' := by sorry
