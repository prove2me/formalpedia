-- Prove2me | Theorems.hex_27.hex_e0.Thm_GlobalTheory_NormLevelCompare_unramified_iff
-- name    : GlobalTheory.NormLevelCompare.unramified_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:25.713317+00:00
-- url     : https://prove2.me/theorems/27e0386f-98e8-56f7-af40-ff2ce8e72b6f
-- title:
--   Norm Level Compare: unramified iff
-- statement:
--   The Norm Level Compare construction uses the unramified iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L545-L550
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L545-L550

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
omit [Algebra K E]

theorem GlobalTheory.NormLevelCompare.unramified_iff :
    (∀ P : HeightOneSpectrum (𝓞 E),
      Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) P.asIdeal) ↔
    ∀ (P : Ideal (𝓞 E)) [P.IsPrime], P ≠ ⊥ →
      Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) P := by sorry
