-- Prove2me | Theorems.hex_0d.hex_05.Thm_GlobalTheory_GramExp_lie_of_herm
-- name    : GlobalTheory.GramExp.lie_of_herm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:41:15.82264+00:00
-- url     : https://prove2.me/theorems/0d05f767-0091-5c67-a624-d97a6808bf13
-- title:
--   Gram Exp: lie of herm
-- statement:
--   The Gram Exp construction uses the lie of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetImageBall.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetImageBall.lean#L223-L226

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetImageBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SnMass
open scoped ENNReal
open GlobalTheory GlobalTheory.GramExp

theorem GlobalTheory.GramExp.lie_of_herm {N : ℕ} {H A : Matrix (Fin N) (Fin N) ℂ} (h1 : Hᴴ = H) (h2 : H * H = 1) (hA : Aᴴ = A) :
    (H * (Complex.I • A))ᴴ * H + H * (H * (Complex.I • A)) = 0 := by sorry
