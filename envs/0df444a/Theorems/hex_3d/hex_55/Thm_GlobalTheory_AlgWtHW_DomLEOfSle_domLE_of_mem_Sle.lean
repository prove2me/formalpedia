-- Prove2me | Theorems.hex_3d.hex_55.Thm_GlobalTheory_AlgWtHW_DomLEOfSle_domLE_of_mem_Sle
-- name    : GlobalTheory.AlgWtHW.DomLEOfSle.domLE_of_mem_Sle
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:34.161939+00:00
-- url     : https://prove2.me/theorems/3d551a8d-0dee-44ca-9283-cffd7e947352
-- title:
--   Dom LEOf Sle: dom LE of mem Sle
-- statement:
--   The Dom LEOf Sle construction uses the dom LE of mem Sle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominanceOrderLEOfMemSpanWeightVectorsDominatedB.lean#L34-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominanceOrderLEOfMemSpanWeightVectorsDominatedB.lean#L34-L90

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW GlobalTheory.AlgWtHW.DomLEOfSle

theorem GlobalTheory.AlgWtHW.DomLEOfSle.domLE_of_mem_Sle : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ (μ lam : Fin n → ℤ) (w : ι → ℂ),
    IsWtVec Φ μ w → w ≠ 0 → w ∈ Sle Φ lam → DomLE μ lam := by sorry
