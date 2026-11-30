-- Prove2me | Theorems.hex_01.hex_e0.Thm_GlobalTheory_PointFlag_type_unique
-- name    : GlobalTheory.PointFlag.type_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:16:31.98172+00:00
-- url     : https://prove2.me/theorems/01e05407-dee7-5fdb-88e3-bf69a8291b6b
-- title:
--   Point Flag: type unique
-- statement:
--   The Point Flag construction uses the type unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CanonicalFlagExistsUniqueSemistable.lean#L268-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CanonicalFlagExistsUniqueSemistable.lean#L268-L287

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)
variable {I x} {a : ℕ} {S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)} {τ : Fin a → ℝ}

theorem GlobalTheory.PointFlag.type_unique {a a' : ℕ} {j : Fin a → ℕ} {τ : Fin a → ℝ} {j' : Fin a' → ℕ} {τ' : Fin a' → ℝ}
    (h : HasType I x j τ) (h' : HasType I x j' τ') :
    ∃ e : a = a', (∀ i, j i = j' (Fin.cast e i)) ∧ ∀ i, τ i = τ' (Fin.cast e i) := by sorry
