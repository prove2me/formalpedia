-- Prove2me | Theorems.hex_2d.hex_9e.Thm_GlobalTheory_JSW_CauchyGlue_cauchy_formal
-- name    : GlobalTheory.JSW.CauchyGlue.cauchy_formal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:54:16.887332+00:00
-- url     : https://prove2.me/theorems/2d9eb029-32cf-5d2b-a9d0-973cafe2351f
-- title:
--   Cauchy Glue: cauchy formal
-- statement:
--   The Cauchy Glue construction uses the cauchy formal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CauchyIdentitySchurFormalDegree.lean#L57-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CauchyIdentitySchurFormalDegree.lean#L57-L87

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_44.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDet
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacobiTrudiAlternantExpansionStatement
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurPolynomialPadZerosEqJacobiTrudiDeterminantStatement
import Definitions.hex_ba.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyIdentitySchurFormalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.CauchyGlue

theorem GlobalTheory.JSW.CauchyGlue.cauchy_formal : ∀ {m n : ℕ} (hmn : m ≤ n) (α : Fin n → ℂ) (β : Fin m → ℂ) (d : ℕ),
    ∑ l ∈ GlobalTheory.JSW.antiParts m d, GlobalTheory.JSW.schurAt (GlobalTheory.JSW.padTo hmn l) α * GlobalTheory.JSW.schurAt l β =
      ∑ k ∈ Finset.Nat.antidiagonalTuple m d,
        ∏ j, MvPolynomial.eval₂ (Int.castRingHom ℂ) α (MvPolynomial.hsymm (Fin n) ℤ (k j)) * β j ^ (k j) := by sorry
