-- Prove2me | Theorems.hex_30.hex_fa.Thm_GlobalTheory_Per_untilt_natural
-- name    : GlobalTheory.Per.untilt_natural
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:40.750851+00:00
-- url     : https://prove2.me/theorems/30fa4345-e053-5cc9-be48-df8b1231b8d3
-- title:
--   Per: untilt natural
-- statement:
--   The Per construction uses the untilt natural property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineThetaNatural.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineThetaNatural.lean#L11-L24

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_e8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineThetaNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory GlobalTheory.Per

theorem GlobalTheory.Per.untilt_natural {O : Type} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (σ : O →+* O) (τ : PreTilt O p →+* PreTilt O p)
    (h : ∀ (x : PreTilt O p) (n : ℕ) (y : O),
      PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {(p : O)}) y →
        PreTilt.coeff n (τ x) = Ideal.Quotient.mk (Ideal.span {(p : O)}) (σ y))
    (x : PreTilt O p) : (τ x).untilt = σ x.untilt := by sorry
