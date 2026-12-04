-- Prove2me | Theorems.hex_08.hex_54.Thm_GlobalTheory_PMon_ResR_fil_mul_entries
-- name    : GlobalTheory.PMon.ResR.fil_mul_entries
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:48:02.229559+00:00
-- url     : https://prove2.me/theorems/0854b156-3eb2-5d1d-acc7-46b213452dc6
-- title:
--   Res R: fil mul entries
-- statement:
--   The Res R construction uses the fil mul entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBdRPlusUnitMatrixRestrictionLatticeMatrix.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBdRPlusUnitMatrixRestrictionLatticeMatrix.lean#L12-L16

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_bf.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBdRPlusUnitMatrixRestrictionLatticeMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.ResR
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}

theorem GlobalTheory.PMon.ResR.fil_mul_entries {n : Type} [Fintype n] {A B : Matrix n n P.R.BdR}
    (hA : ∀ i j, A i j ∈ Fil P 0) (hB : ∀ i j, B i j ∈ Fil P 0) : ∀ i j, (A * B) i j ∈ Fil P 0 := by sorry
