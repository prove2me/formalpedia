-- Prove2me | Theorems.hex_15.hex_22.Thm_GlobalTheory_Katz_WittHaus_constantCoeff_int
-- name    : GlobalTheory.Katz.WittHaus.constantCoeff_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:50.360378+00:00
-- url     : https://prove2.me/theorems/15221ea5-de6d-5b2e-b95e-375948bb6a24
-- title:
--   Witt Haus: constant Coeff int
-- statement:
--   The Witt Haus construction uses the constant Coeff int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffSubstOfZero.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffSubstOfZero.lean#L30-L49

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.WittHaus

theorem GlobalTheory.Katz.WittHaus.constantCoeff_int (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k} (h : IsLaw μ) {f : MvPowerSeries (Fin d) (Fr p k)}
    (hf : f ∈ quasiLog p h) :
    ∃ w : WittVector p k, coeff 0 f = algebraMap _ (Fr p k) w := by sorry
