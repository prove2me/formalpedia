-- Prove2me | Theorems.hex_3e.hex_b5.Thm_GlobalTheory_HodgeTateGlobal_sum_low
-- name    : GlobalTheory.HodgeTateGlobal.sum_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:29.77917+00:00
-- url     : https://prove2.me/theorems/3eb59ab0-e561-557d-be60-0a72339fa819
-- title:
--   Hodge Tate Global: sum low
-- statement:
--   The Hodge Tate Global construction uses the sum low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L58-L63

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal

theorem GlobalTheory.HodgeTateGlobal.sum_low {A : Type*} [AddCommMonoid A] {N r j : ℕ} (hr : r = j) (hj : j ≤ N) (f : Fin r → A) (g : Fin N → A)
    (h : ∀ (l : Fin r) (i : Fin N), (i : ℕ) = l → f l = g i) :
    ∑ l, f l = ∑ i ∈ univ.filter (fun i : Fin N => (i : ℕ) < j), g i := by sorry
