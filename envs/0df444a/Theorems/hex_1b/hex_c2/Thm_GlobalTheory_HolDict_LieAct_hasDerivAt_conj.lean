-- Prove2me | Theorems.hex_1b.hex_c2.Thm_GlobalTheory_HolDict_LieAct_hasDerivAt_conj
-- name    : GlobalTheory.HolDict.LieAct.hasDerivAt_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:52:46.318382+00:00
-- url     : https://prove2.me/theorems/1bc2a8c7-f4e5-57d3-bb93-b87a13deaa03
-- title:
--   Lie Act: has Deriv At conj
-- statement:
--   The Lie Act construction uses the has Deriv At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexifiedDerivedActionIsLieAction.lean#L135-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexifiedDerivedActionIsLieAction.lean#L135-L143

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
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.HolDict.LieAct.hasDerivAt_conj {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : Mt n →ₗ[ℂ] E) (X Y : Mt n) :
    HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • -X) * Y * NormedSpace.exp (t • X))) (L (Y * X - X * Y)) 0 := by sorry
