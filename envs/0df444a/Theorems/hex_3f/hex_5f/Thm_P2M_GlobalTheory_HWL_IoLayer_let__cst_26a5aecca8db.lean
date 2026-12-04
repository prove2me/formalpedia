-- Prove2me | Theorems.hex_3f.hex_5f.Thm_P2M_GlobalTheory_HWL_IoLayer_let__cst_26a5aecca8db
-- name    : P2M_GlobalTheory_HWL_IoLayer_let__cst_26a5aecca8db
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:48.015299+00:00
-- url     : https://prove2.me/theorems/3f5f9c8d-5047-578d-a0f4-2213f10f7144
-- title:
--   P2 M Global Theory HWL Io Layer let  cst 26a5aecca8db: P2 M Global Theory HWL Io Layer let  cst 26a5aecca8db
-- statement:
--   The P2 M Global Theory HWL Io Layer let  cst 26a5aecca8db construction uses the P2 M Global Theory HWL Io Layer let  cst 26a5aecca8db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTeichmullerOfFrobenius.lean#L505-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTeichmullerOfFrobenius.lean#L505-L509

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {O S : Type} [CommRing O] [CommRing S] [Algebra O S] {n : ℕ}

theorem P2M_GlobalTheory_HWL_IoLayer_let__cst_26a5aecca8db (φ₀ : O⟦X⟧ →ₐ[O] O⟦X⟧) (o : ZMod n → O) :
    letφ φ₀ (cst O n o) = cst O n fun i => o (i - 1) := by sorry

alias «GlobalTheory».«HWL».«IoLayer».«letφ_cst» := P2M_GlobalTheory_HWL_IoLayer_let__cst_26a5aecca8db
