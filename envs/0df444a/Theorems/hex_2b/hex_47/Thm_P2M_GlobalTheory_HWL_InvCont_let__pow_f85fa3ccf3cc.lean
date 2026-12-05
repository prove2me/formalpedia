-- Prove2me | Theorems.hex_2b.hex_47.Thm_P2M_GlobalTheory_HWL_InvCont_let__pow_f85fa3ccf3cc
-- name    : P2M_GlobalTheory_HWL_InvCont_let__pow_f85fa3ccf3cc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:27.957502+00:00
-- url     : https://prove2.me/theorems/2b47a883-d293-552d-ba87-2a32bfd8da71
-- title:
--   P2 M Global Theory HWL Inv Cont let  pow f85fa3ccf3cc: P2 M Global Theory HWL Inv Cont let  pow f85fa3ccf3cc
-- statement:
--   The P2 M Global Theory HWL Inv Cont let  pow f85fa3ccf3cc construction uses the P2 M Global Theory HWL Inv Cont let  pow f85fa3ccf3cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L230-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L230-L245

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {O L : Type} [CommRing O] [Field L] [Algebra ℤ_[l] O] [Algebra ℤ_[l] L] [Algebra O L]
  [IsScalarTower ℤ_[l] O L]
omit [Fact l.Prime] [Algebra ℤ_[l] O]

theorem P2M_GlobalTheory_HWL_InvCont_let__pow_f85fa3ccf3cc (n : ℕ) (φ : O⟦X⟧ →ₐ[O] O⟦X⟧) (q : O⟦X⟧) (hq : X * q = (1 + X) ^ l - 1) (hφ : φ X = X * q)
    (j : ℕ) : ∀ k, (letφ (n := n) φ ^ j) (fun _ => q) k = ∑ i ∈ Finset.range l, ((1 + X) ^ l ^ j) ^ i := by sorry

alias «GlobalTheory».«HWL».«InvCont».«letφ_pow» := P2M_GlobalTheory_HWL_InvCont_let__pow_f85fa3ccf3cc
