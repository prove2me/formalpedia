-- Prove2me | Theorems.hex_08.hex_40.Thm_GlobalTheory_Dec_IwKC_lo_inv
-- name    : GlobalTheory.Dec.IwKC.lo_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:25.705129+00:00
-- url     : https://prove2.me/theorems/0840cc1c-841b-5c50-a9a8-931e15b6f011
-- title:
--   Iw KC: lo inv
-- statement:
--   The Iw KC construction uses the lo inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L38-L41

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.IwKC
variable {n : ℕ}

theorem GlobalTheory.Dec.IwKC.lo_inv {a : Matrix (Fin n) (Fin n) ℂ} (ha : IsLo a) (hu : IsUnit a) : IsLo a⁻¹ := by sorry
