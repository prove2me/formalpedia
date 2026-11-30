-- Prove2me | Theorems.hex_01.hex_5b.Thm_GlobalTheory_QuotCoord_exists_coisometry
-- name    : GlobalTheory.QuotCoord.exists_coisometry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:49:42.844985+00:00
-- url     : https://prove2.me/theorems/015b6f52-4450-4c73-bf3e-6555d6a46fe8
-- title:
--   Quot Coord: exists coisometry
-- statement:
--   The Quot Coord construction uses the exists coisometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/QuotientLatticeRealizedIsometrically.lean#L29-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/QuotientLatticeRealizedIsometrically.lean#L29-L79

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_bc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientLatticeRealizedIsometrically
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.QuotCoord

theorem GlobalTheory.QuotCoord.exists_coisometry {n m : ℕ} (P P' : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (h : P ≤ P')
    (hm : m + Module.finrank ℂ P = Module.finrank ℂ P') :
    ∃ Q : Matrix (Fin m) (Fin n) ℂ, Q * Qᴴ = 1 ∧
      (∀ z, (WithLp.toLp 2 (Qᴴ *ᵥ z) : EuclideanSpace ℂ (Fin n)) ∈ P') ∧
      (∀ u ∈ P', u - WithLp.toLp 2 (Qᴴ *ᵥ (Q *ᵥ u.ofLp)) ∈ P) ∧
      (∀ u ∈ P', ‖Pᗮ.starProjection u‖ = cnorm (Q *ᵥ u.ofLp)) := by sorry
