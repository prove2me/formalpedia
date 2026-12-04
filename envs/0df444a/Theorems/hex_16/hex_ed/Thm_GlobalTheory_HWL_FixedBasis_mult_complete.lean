-- Prove2me | Theorems.hex_16.hex_ed.Thm_GlobalTheory_HWL_FixedBasis_mult_complete
-- name    : GlobalTheory.HWL.FixedBasis.mult_complete
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:11:51.243278+00:00
-- url     : https://prove2.me/theorems/16ed5c06-277e-5d87-a771-a00e05ff5e95
-- title:
--   Fixed Basis: mult complete
-- statement:
--   The Fixed Basis construction uses the mult complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicKernelFixedBasisWittTensorLattic.lean#L115-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicKernelFixedBasisWittTensorLattic.lean#L115-L137

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

theorem GlobalTheory.HWL.FixedBasis.mult_complete (b : Module.Basis ι R M) (p : R) [h : IsAdicComplete (Ideal.span {p}) R]
    (f : ℕ → M) (hf : ∀ n, f (n + 1) - f n ∈ mult M p n) : ∃ L, ∀ n, f n - L ∈ mult M p n := by sorry
