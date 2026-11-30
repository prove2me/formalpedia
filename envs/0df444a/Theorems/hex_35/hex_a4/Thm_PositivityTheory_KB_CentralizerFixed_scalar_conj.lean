-- Prove2me | Theorems.hex_35.hex_a4.Thm_PositivityTheory_KB_CentralizerFixed_scalar_conj
-- name    : PositivityTheory.KB.CentralizerFixed.scalar_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:28:01.895728+00:00
-- url     : https://prove2.me/theorems/35a4d40d-4080-572f-89d4-1911e84a2a2b
-- title:
--   Centralizer Fixed: scalar conj
-- statement:
--   The Centralizer Fixed construction uses the scalar conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ActLEqOfScalar.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ActLEqOfScalar.lean#L10-L23

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
import Definitions.hex_49.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ActLEqOfScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed

theorem PositivityTheory.KB.CentralizerFixed.scalar_conj {N : ℕ} (c : ℂ) (hc : c ≠ 0) (M : Matrix (Fin N) (Fin N) ℂ) :
    ((Matrix.scalar (Fin N) c)⁻¹)ᴴ * M * (Matrix.scalar (Fin N) c)⁻¹ =
      (((‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) • M := by sorry
