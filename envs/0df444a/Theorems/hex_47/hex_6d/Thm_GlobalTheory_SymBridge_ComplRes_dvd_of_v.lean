-- Prove2me | Theorems.hex_47.hex_6d.Thm_GlobalTheory_SymBridge_ComplRes_dvd_of_v
-- name    : GlobalTheory.SymBridge.ComplRes.dvd_of_v
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:33:48.105822+00:00
-- url     : https://prove2.me/theorems/476dda90-6650-57cc-9196-c3f408ba1915
-- title:
--   Compl Res: dvd of v
-- statement:
--   The Compl Res construction uses the dvd of v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ResiduesOfCompletionAtPrimeWithUniformizer.lean#L215-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ResiduesOfCompletionAtPrimeWithUniformizer.lean#L215-L238

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}

theorem GlobalTheory.SymBridge.ComplRes.dvd_of_v (h : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (m : ℕ) :
    ∀ z : ℤ, valuation k (z : k) ≤ valuation k (ϖ : k) ^ m → (q : ℤ) ^ m ∣ z := by sorry
