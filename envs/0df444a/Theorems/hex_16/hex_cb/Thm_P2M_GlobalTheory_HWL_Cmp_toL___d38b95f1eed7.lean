-- Prove2me | Theorems.hex_16.hex_cb.Thm_P2M_GlobalTheory_HWL_Cmp_toL___d38b95f1eed7
-- name    : P2M_GlobalTheory_HWL_Cmp_toL___d38b95f1eed7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:22:53.883196+00:00
-- url     : https://prove2.me/theorems/16cba417-d124-5543-ac92-a8407fac3878
-- title:
--   P2 M Global Theory HWL Cmp to L   d38b95f1eed7: P2 M Global Theory HWL Cmp to L   d38b95f1eed7
-- statement:
--   The P2 M Global Theory HWL Cmp to L   d38b95f1eed7 construction uses the P2 M Global Theory HWL Cmp to L   d38b95f1eed7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodDiscExtensionTateElement.lean#L229-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodDiscExtensionTateElement.lean#L229-L236

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
open TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : _root_.Formalism.WeaklyAdmissibleFiltrations.PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : _root_.GlobalTheory.HWL.WGam PD LL O v n s}

theorem P2M_GlobalTheory_HWL_Cmp_toL___d38b95f1eed7 (R : _root_.GlobalTheory.HWL.WSer Γ) (g : Γ.Gam) (a : _root_.Formalism.BasicNotions.LetA O n) :
    _root_.GlobalTheory.HWL.Cmp.toL O LL n (_root_.Formalism.BasicNotions.letγ (R.γ₀ g) a) = _root_.GlobalTheory.HWL.Cmp.γL R g (_root_.GlobalTheory.HWL.Cmp.toL O LL n a) := by sorry

alias «GlobalTheory».«HWL».«Cmp».«toL_γ» := P2M_GlobalTheory_HWL_Cmp_toL___d38b95f1eed7
