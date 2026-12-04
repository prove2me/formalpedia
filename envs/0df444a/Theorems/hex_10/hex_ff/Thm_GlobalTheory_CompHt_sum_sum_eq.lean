-- Prove2me | Theorems.hex_10.hex_ff.Thm_GlobalTheory_CompHt_sum_sum_eq
-- name    : GlobalTheory.CompHt.sum_sum_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:22:43.829269+00:00
-- url     : https://prove2.me/theorems/10ff9ff7-5179-5b2e-9955-4646971ae681
-- title:
--   Comp Ht: sum sum eq
-- statement:
--   The Comp Ht construction uses the sum sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L125-L130

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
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
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K : Type} [Field K] {N N' : ℕ}

theorem GlobalTheory.CompHt.sum_sum_eq {Ω : Type} [CommRing Ω] [Algebra K Ω] {M : Matrix (Fin N) (Fin N') K}
    {P : Matrix (Fin N') (Fin N) K} (h : M * P = 1) (y : Fin N → Ω) (j : Fin N) :
    ∑ k, algebraMap K Ω (P k j) * ∑ i, algebraMap K Ω (M i k) * y i = y j := by sorry
