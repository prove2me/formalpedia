-- Prove2me | Theorems.hex_07.hex_2a.Thm_GlobalTheory_NL_LevPt_coeff_one_pow_of_deriv
-- name    : GlobalTheory.NL.LevPt.coeff_one_pow_of_deriv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:58:18.55339+00:00
-- url     : https://prove2.me/theorems/072a7db2-82d7-5cb0-a1dc-78eb726578da
-- title:
--   Lev Pt: coeff one pow of deriv
-- statement:
--   The Lev Pt construction uses the coeff one pow of deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLevelExpansionAtRootOfUnity.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLevelExpansionAtRootOfUnity.lean#L22-L34

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open GlobalTheory.NL.LevPt
open PowerSeries

theorem GlobalTheory.NL.LevPt.coeff_one_pow_of_deriv {L : Type} [Field L] (U : PowerSeries L)
    (hU : derivative L U = U) (m : ℕ) : coeff 1 (U ^ m) = (m : L) * constantCoeff U ^ m := by sorry
