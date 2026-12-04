-- Prove2me | Theorems.hex_0c.hex_7e.Thm_GlobalTheory_NL_LevInj_conv_X_pow
-- name    : GlobalTheory.NL.LevInj.conv_X_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:48.380986+00:00
-- url     : https://prove2.me/theorems/0c7e2fc8-0cfd-59da-8ba4-818648dce4db
-- title:
--   Lev Inj: conv X pow
-- statement:
--   The Lev Inj construction uses the conv X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionBasisDivisibility.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionBasisDivisibility.lean#L28-L34

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LevInj
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.LevInj.conv_X_pow (n : ℕ) (f : ℤ → M) (k : ℤ) :
    conv ((PowerSeries.X : PowerSeries L) ^ n) f k = f (k - n) := by sorry
