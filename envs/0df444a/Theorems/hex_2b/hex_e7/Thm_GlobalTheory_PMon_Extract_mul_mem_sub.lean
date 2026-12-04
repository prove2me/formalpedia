-- Prove2me | Theorems.hex_2b.hex_e7.Thm_GlobalTheory_PMon_Extract_mul_mem_sub
-- name    : GlobalTheory.PMon.Extract.mul_mem_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:20:27.081675+00:00
-- url     : https://prove2.me/theorems/2be7a726-56d9-520e-8ba3-efe8a4e5502c
-- title:
--   Extract: mul mem sub
-- statement:
--   The Extract construction uses the mul mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis.lean#L27-L30

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_ea.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Extract

theorem GlobalTheory.PMon.Extract.mul_mem_sub {R N : Type} [CommRing R] [Fintype N] (S : Subring R) {X Y : Matrix N N R}
    (hX : ∀ i j, X i j ∈ S) (hY : ∀ i j, Y i j ∈ S) (i j : N) : (X * Y) i j ∈ S := by sorry
