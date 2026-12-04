-- Prove2me | Theorems.hex_19.hex_39.Thm_GlobalTheory_PcrisTwist_inertia_cyc
-- name    : GlobalTheory.PcrisTwist.inertia_cyc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:23:05.864567+00:00
-- url     : https://prove2.me/theorems/1939aaf5-fefd-55e2-9a56-1277296fab58
-- title:
--   Pcris Twist: inertia cyc
-- statement:
--   The Pcris Twist construction uses the inertia cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateTwistMultiplicationIntertwines.lean#L302-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateTwistMultiplicationIntertwines.lean#L302-L325

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjective
import Definitions.hex_23.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfTensorInj
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateTwistMultiplicationIntertwines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.Pass GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open GlobalTheory.RegularRing
open GlobalTheory GlobalTheory.PcrisTwist
variable {G : Type} [Group G] {Qp K₀ K K₀' K' : Type} [Field Qp] [Field K₀] [Field K]
    [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' BdR] [Algebra K' BdR] [IsScalarTower Qp K' BdR]
    [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
    (PC : PotCrysData G Qp K₀ K K₀' K' B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {U : Type} [AddCommGroup U] [Module LL U] [Module Qp U] [IsScalarTower Qp LL U]
    {W : Type} [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]
variable [IsDomain B] [FiniteDimensional Qp LL]

theorem GlobalTheory.PcrisTwist.inertia_cyc (hf : FracInv PC.PD') (hu : LineUnit PC.PD') :
    PC.IsPotCrys (WeaklyAdmissibleFiltrations.charRep (cycLL PC.PD LL)) ∧ PC.InertiaThrough (WeaklyAdmissibleFiltrations.charRep (cycLL PC.PD LL)) {1} := by sorry
