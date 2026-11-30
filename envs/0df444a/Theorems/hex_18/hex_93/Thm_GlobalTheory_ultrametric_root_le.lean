-- Prove2me | Theorems.hex_18.hex_93.Thm_GlobalTheory_ultrametric_root_le
-- name    : GlobalTheory.ultrametric_root_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:42.955649+00:00
-- url     : https://prove2.me/theorems/1893ac80-0016-4877-8073-e1495136c81d
-- title:
--   Global Theory: ultrametric root le
-- statement:
--   The Global Theory construction uses the ultrametric root le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UltrametricRootLe.lean#L18-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UltrametricRootLe.lean#L18-L62

import Mathlib
import Definitions.hex_f8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricRootLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.ultrametric_root_le : ∀ {A K : Type} [CommRing A] [Field K] (w : AbsoluteValue K ℝ), (∀ x y, w (x + y) ≤ max (w x) (w y)) →
    ∀ (ψ : A →+* K) {d : ℕ} (ζ : Fin d → K), (∀ j, w (ζ j) ≤ 1) →
    ∀ (p : Polynomial (MvPolynomial (Fin d) A)), p.Monic → ∀ (α : K),
      p.eval₂ (MvPolynomial.eval₂Hom ψ ζ) α = 0 → ∀ (B : ℝ), 1 ≤ B →
      (∀ l < p.natDegree, ∀ s ∈ (p.coeff l).support, w (ψ ((p.coeff l).coeff s)) ≤ B) → w α ≤ B := by sorry
