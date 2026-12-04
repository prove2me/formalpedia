-- Prove2me | Theorems.hex_3d.hex_dd.Thm_GlobalTheory_HodgeTateGlobal_evC_liePow_inr
-- name    : GlobalTheory.HodgeTateGlobal.evC_liePow_inr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:37.293006+00:00
-- url     : https://prove2.me/theorems/3ddd2a83-bce9-5773-b3d0-c3e82b6ada29
-- title:
--   Hodge Tate Global: ev C lie Pow inr
-- statement:
--   The Hodge Tate Global construction uses the ev C lie Pow inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L159-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L159-L161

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
variable {D : D7} {N : ℕ}
variable {p : ℕ} [Fact p.Prime] {rk : Emb D p → ℕ} (M : Mdl D p N rk) (rt : Bool × Rt D.what₂.Tau N → M.Z.LB)

theorem GlobalTheory.HodgeTateGlobal.evC_liePow_inr (j k : ℕ) (τ : D.what₂.Tau) : evC M rt (liePow j k (Sum.inr τ)) =
    ∑ i ∈ univ.filter (fun i : Fin N => j ≤ (i : ℕ)), (-M.Z.c1 (rt (false, (τ, i)))) ^ k := by sorry
