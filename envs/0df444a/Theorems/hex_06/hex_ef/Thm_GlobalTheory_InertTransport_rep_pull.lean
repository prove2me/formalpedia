-- Prove2me | Theorems.hex_06.hex_ef.Thm_GlobalTheory_InertTransport_rep_pull
-- name    : GlobalTheory.InertTransport.rep_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:24:31.083948+00:00
-- url     : https://prove2.me/theorems/06ef54c1-268a-52ff-b582-79c4b8bf3228
-- title:
--   Inert Transport: rep pull
-- statement:
--   The Inert Transport construction uses the rep pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorEigenGoodPlaceSecond.lean#L144-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorEigenGoodPlaceSecond.lean#L144-L167

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_af.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertSatakeParametersEqOfIso
import Definitions.hex_d6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosetsStatement
import Definitions.hex_7a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegralStatement
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosetsStatement
import Definitions.hex_9f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDoubleCosetOperatorEqInertHeckeOperator
import Definitions.hex_d9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonalStatement
import Definitions.hex_58.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompactStatement
import Definitions.hex_1d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEqStatement
import Definitions.hex_06.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutsideStatement
import Definitions.hex_1b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceIdempotentMulEqSelfOfSupported
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Definitions.hex_2f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorEigenGoodPlaceSecond
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct
open GlobalTheory GlobalTheory.InertTransport
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.InertTransport.rep_pull {D : D7} (hF : D.host.F = maximalRealSubfield D.host.E) {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ}
    (PV : Formalism.IndefR.principalLevelFrame.RowPsi V n) (hV : GlobalTheory.NJoin.StdFrame hF PV) {Pp : HeightOneSpectrum (𝓞 D.host.E)} {d : List ℤ}
    (hd : GlobalTheory.Hk3.IsLab V Pp d) {v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))} (hv : NG.OverPl Pp v) :
    ∃ (a : GAf D.host.E n) (R₀ : Finset (GAf D.host.E n)), TrivOutside {v} a ∧
      GlobalTheory.SphLabelOps.Reps (GlobalTheory.InertSph.Kv D.host.E n v) a R₀ ∧
      ∀ (M : Type) [AddCommMonoid M] (F : Formalism.L2.Theta.GA D V → M),
        ∑ γ ∈ GlobalTheory.Hk3.rep V Pp d, F γ = ∑ γ ∈ R₀, F (PV.ψ γ) := by sorry
