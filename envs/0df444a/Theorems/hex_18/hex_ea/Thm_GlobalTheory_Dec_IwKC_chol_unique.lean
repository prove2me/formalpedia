-- Prove2me | Theorems.hex_18.hex_ea.Thm_GlobalTheory_Dec_IwKC_chol_unique
-- name    : GlobalTheory.Dec.IwKC.chol_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:28:18.227224+00:00
-- url     : https://prove2.me/theorems/18ea1f23-d7fb-51f7-915c-5ca63b8f1e6c
-- title:
--   Iw KC: chol unique
-- statement:
--   The Iw KC construction uses the chol unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L48-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L48-L107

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

theorem GlobalTheory.Dec.IwKC.chol_unique {b b' : Matrix (Fin n) (Fin n) ℂ} (hb : IsLo b) (hb' : IsLo b')
    (hp : ∀ i, 0 < b i i) (hp' : ∀ i, 0 < b' i i) (h : bᴴ * b = b'ᴴ * b') : b = b' := by sorry
