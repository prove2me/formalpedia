-- Prove2me | Theorems.hex_10.hex_ae.Thm_GlobalTheory_BundleIsoGlue_normalise
-- name    : GlobalTheory.BundleIsoGlue.normalise
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:00:56.80427+00:00
-- url     : https://prove2.me/theorems/10ae4498-dfec-4e77-a16f-2b5d9ac5bb08
-- title:
--   Bundle Iso Glue: normalise
-- statement:
--   The Bundle Iso Glue construction uses the normalise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleIsomorphismLocalToGlobal.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleIsomorphismLocalToGlobal.lean#L35-L53

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EntireApplyEqOfPeriodicOfSpanReal
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoGlue
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {τ : E → Matrix (Fin g) (Fin g) ℂ}
  {j₁ j₂ : Fl g → Pt E g → ℂ}

theorem GlobalTheory.BundleIsoGlue.normalise {U : Set E} {φ : Pt E g → ℂ} (h : IsBundleIso U τ (stdLat g) j₁ j₂ φ) :
    IsBundleIso U τ (stdLat g) j₁ j₂ (fun P => φ P / φ (zeroSec g P.1)) ∧
      ∀ b ∈ U, (fun P : Pt E g => φ P / φ (zeroSec g P.1)) (zeroSec g b) = 1 := by sorry
