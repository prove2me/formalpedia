-- Prove2me | Theorems.hex_08.hex_44.Thm_GlobalTheory_JacFactor_isCuspidal_of_isSubquotient
-- name    : GlobalTheory.JacFactor.isCuspidal_of_isSubquotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:51:00.911953+00:00
-- url     : https://prove2.me/theorems/084498b6-0b97-5d7e-8554-f8e6af858538
-- title:
--   Jac Factor: is Cuspidal of is Subquotient
-- statement:
--   The Jac Factor construction uses the is Cuspidal of is Subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalOfIsSubquotient.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalOfIsSubquotient.lean#L23-L29

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetNontrivial
import Definitions.hex_39.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleQuotientFinitelyGeneratedRepStatement
import Definitions.hex_9d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedJacquetTwoBlocksFinitelyGeneratedStatement
import Definitions.hex_e7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalJacquetModuleSecondBlockOfVanishingStatement
import Definitions.hex_aa.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmoothDualNeZeroAtVectorStatement
import Definitions.hex_08.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableComplexRepOfSupercuspidalUnitaryCeStatement
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroIntertwiningMapFromUnitarySupercuspStatement
import Definitions.hex_b7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorLiftEquivariantMapsOfIrreducibleStatement
import Definitions.hex_13.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivExteriorTensorOfIrreducibleProdRepStatement
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalOfIsSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
open GlobalTheory GlobalTheory.JacFactor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.JacFactor.isCuspidal_of_isSubquotient {n V W : Type} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GL n k) V} {τ : Representation ℂ (GL n k) W}
    (hτ : IsCuspidal τ) (h : IsSubquotient π τ) : IsCuspidal π := by sorry
