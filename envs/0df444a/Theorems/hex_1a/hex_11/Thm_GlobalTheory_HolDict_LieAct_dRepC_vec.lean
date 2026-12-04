-- Prove2me | Theorems.hex_1a.hex_11.Thm_GlobalTheory_HolDict_LieAct_dRepC_vec
-- name    : GlobalTheory.HolDict.LieAct.dRepC_vec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:53:32.418737+00:00
-- url     : https://prove2.me/theorems/1a11630d-b290-5870-9451-0f368edaf0cc
-- title:
--   Lie Act: d Rep C vec
-- statement:
--   The Lie Act construction uses the d Rep C vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexifiedDerivedActionIsLieAction.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexifiedDerivedActionIsLieAction.lean#L117-L124

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_57.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.LieAct
open Matrix Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.HolDict
open scoped InnerProductSpace ContDiff Topology
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {G : Mt n} {π : Mt n → (H →L[ℂ] H)}

theorem GlobalTheory.HolDict.LieAct.dRepC_vec (hh : G.IsHermitian) (hd : G.det ≠ 0) {v w : H} (hv : v ∈ SmVec.smSub G π)
    (hw : w ∈ SmVec.smSub G π) (a : ℂ) (Z : Mt n) :
    dRepC G π Z (a • v + w) = a • dRepC G π Z v + dRepC G π Z w := by sorry
