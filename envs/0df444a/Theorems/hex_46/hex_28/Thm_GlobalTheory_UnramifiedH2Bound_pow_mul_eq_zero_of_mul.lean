-- Prove2me | Theorems.hex_46.hex_28.Thm_GlobalTheory_UnramifiedH2Bound_pow_mul_eq_zero_of_mul
-- name    : GlobalTheory.UnramifiedH2Bound.pow_mul_eq_zero_of_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:56.828815+00:00
-- url     : https://prove2.me/theorems/4628343b-2ff1-51ca-a3be-03e13a6fe353
-- title:
--   Unramified H2 Bound: pow mul eq zero of mul
-- statement:
--   The Unramified H2 Bound construction uses the pow mul eq zero of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMulEqZeroOfMul.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMulEqZeroOfMul.lean#L18-L37

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_5f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2BoundedTwist
import Definitions.hex_aa.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPowMovesPadicRootOfUnity
import Definitions.hex_23.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulEqZeroOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.UnramifiedH2Bound
open GlobalTheory.ShapeNeg GlobalTheory.CyclotomicH2Bound

theorem GlobalTheory.UnramifiedH2Bound.pow_mul_eq_zero_of_mul {p : ℕ} (hp : p.Prime) {n m : ℕ} {b : ℤ} (hb : ¬ ((p : ℤ) ^ m ∣ b))
    {x : ZMod (p ^ n)} (hx : (b : ZMod (p ^ n)) * x = 0) : ((p ^ m : ℕ) : ZMod (p ^ n)) * x = 0 := by sorry
