-- Prove2me | Theorems.hex_09.hex_9a.Thm_GlobalTheory_BSP_KernelDescent_mul_eq_of_ker
-- name    : GlobalTheory.BSP.KernelDescent.mul_eq_of_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:00:59.161304+00:00
-- url     : https://prove2.me/theorems/099a5c92-7b27-56ec-94d4-cbdb312122e8
-- title:
--   Kernel Descent: mul eq of ker
-- statement:
--   The Kernel Descent construction uses the mul eq of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKernelVectorMemOEOfFrobeniusStable.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKernelVectorMemOEOfFrobeniusStable.lean#L26-L34

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_98.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantMemReductionOfFrobeniusEquationStatement
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EchelonProjectorKernelFrobeniusStatement
import Definitions.hex_f4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKernelVectorMemOEOfFrobeniusStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.KernelDescent

theorem GlobalTheory.BSP.KernelDescent.mul_eq_of_ker {C : Type*} [CommRing C] {d : ℕ} (Y Q M : Matrix (Fin d) (Fin d) C)
    (hQ : ∀ v, Y.mulVec v = 0 → Q.mulVec v = v) (hM : Y * M = 0) : Q * M = M := by sorry
