-- Prove2me | Theorems.hex_1d.hex_3a.Thm_GlobalTheory_PairOrbit_mem_stab
-- name    : GlobalTheory.PairOrbit.mem_stab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:12:49.86992+00:00
-- url     : https://prove2.me/theorems/1d3a00c2-eeb2-55f2-8e92-570a87b0487f
-- title:
--   Pair Orbit: mem stab
-- statement:
--   The Pair Orbit construction uses the mem stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L329-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L329-L346

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.PairOrbit
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
attribute [local instance] GlobalTheory.PairOrbit.countable_GL
attribute [local instance] GlobalTheory.PairOrbit.countable_field
attribute [local instance] GlobalTheory.PairOrbit.countable_cls
attribute [local instance] GlobalTheory.PairOrbit.countable_ideal

theorem GlobalTheory.PairOrbit.mem_stab {k : ℕ} (L : Submodule (𝓞 E) (Fin (k + 1) → E)) (x : MatInf E (k + 1)) :
    x ∈ {x | x ∈ autGL E (k + 1) L ∧ ∀ w a, x w a 0 = if a = 0 then 1 else 0} ↔
      ∃ γ ∈ stabSub L (Pi.single 0 1), emb γ = x := by sorry
