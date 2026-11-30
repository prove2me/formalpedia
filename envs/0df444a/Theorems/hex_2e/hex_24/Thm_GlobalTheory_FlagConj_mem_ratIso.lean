-- Prove2me | Theorems.hex_2e.hex_24.Thm_GlobalTheory_FlagConj_mem_ratIso
-- name    : GlobalTheory.FlagConj.mem_ratIso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:40:39.949628+00:00
-- url     : https://prove2.me/theorems/2e243e6b-28d0-40d0-ae6d-54172443e4df
-- title:
--   Flag Conj: mem rat Iso
-- statement:
--   The Flag Conj construction uses the mem rat Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagsConjugateOfSameAdaptedModels.lean#L172-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagsConjugateOfSameAdaptedModels.lean#L172-L174

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagsConjugateOfSameAdaptedModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagConj

theorem GlobalTheory.FlagConj.mem_ratIso (I : AutInst) (γ : GL (Fin I.n) I.E) (N : Submodule (𝓞 I.E) (Fin I.n → I.E))
    (z : Fin I.n → I.E) :
    z ∈ GlobalTheory.PointEquivariance.ratIso I γ N ↔ ∃ y ∈ N, (γ : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ y = z := by sorry
