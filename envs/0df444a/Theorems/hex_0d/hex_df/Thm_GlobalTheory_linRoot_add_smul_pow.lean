-- Prove2me | Theorems.hex_0d.hex_df.Thm_GlobalTheory_linRoot_add_smul_pow
-- name    : GlobalTheory.linRoot_add_smul_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:08.098105+00:00
-- url     : https://prove2.me/theorems/0ddf9399-688d-5f53-bb08-9409279518b2
-- title:
--   Global Theory: lin Root add smul pow
-- statement:
--   The Global Theory construction uses the lin Root add smul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoZeroOfOpenSetLinearRoots.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoZeroOfOpenSetLinearRoots.lean#L13-L20

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_f0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoZeroOfOpenSetLinearRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Filter Topology
open GlobalTheory

theorem GlobalTheory.linRoot_add_smul_pow {ι : Type} [Fintype ι] {N : ℕ} (u w : ι → Fin N → ℝ) (t : ℝ)
    (d : ℕ) :
    linRoot (u + t • w) ^ d = ∑ k ∈ Finset.range (d + 1),
      (t ^ k * (d.choose k : ℝ)) • (linRoot w ^ k * linRoot u ^ (d - k)) := by sorry
