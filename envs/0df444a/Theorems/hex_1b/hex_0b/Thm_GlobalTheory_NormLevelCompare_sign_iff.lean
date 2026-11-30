-- Prove2me | Theorems.hex_1b.hex_0b.Thm_GlobalTheory_NormLevelCompare_sign_iff
-- name    : GlobalTheory.NormLevelCompare.sign_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:08.517134+00:00
-- url     : https://prove2.me/theorems/1b0bd7b3-39a3-595f-8a15-3c15a7264b5d
-- title:
--   Norm Level Compare: sign iff
-- statement:
--   The Norm Level Compare construction uses the sign iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L509-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L509-L514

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
omit [IsCMField E] [NumberField E]

theorem GlobalTheory.NormLevelCompare.sign_iff (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) {σ : K →+* ℂ}
    (hσ : σ δ = Complex.I * (Real.sqrt d : ℂ)) (ξ : E) :
    (∀ τ : E →+* ℂ, τ.comp (algebraMap K E) = σ → 0 < (τ ξ).im) ↔
      ∀ τ : E →+* ℂ, τ (algebraMap K E δ) = Complex.I * (Real.sqrt d : ℂ) → 0 < (τ ξ).im := by sorry
