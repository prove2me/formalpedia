-- Prove2me | Theorems.hex_45.hex_c9.Thm_PositivityTheory_Pf1_CLGD_K_SemisimpleInertia_eq_one_of_semisimple
-- name    : PositivityTheory.Pf1.CLGD.K.SemisimpleInertia.eq_one_of_semisimple
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:35:13.656767+00:00
-- url     : https://prove2.me/theorems/45c98372-b437-5acd-b74c-27c0ba3905f4
-- title:
--   Semisimple Inertia: eq one of semisimple
-- statement:
--   The Semisimple Inertia construction uses the eq one of semisimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/SemisimpleInertia.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/SemisimpleInertia.lean#L23-L43

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Definitions.hex_91.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedCharOfCuspidalSpherical
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BernsteinZelevinskyFinitenessHolds
import Definitions.hex_1c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskyGrothendieckPolynomialRingOfSegments
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankEquivariantFunctionalsCongr
import Definitions.hex_4f.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Definitions.hex_3b.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SemisimpleInertia
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.SemisimpleInertia

theorem PositivityTheory.Pf1.CLGD.K.SemisimpleInertia.eq_one_of_semisimple {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (hs : T.IsSemisimple) {m : ℕ} (hd : T.charpoly ∣ (X - 1 : ℂ[X]) ^ m) : T = 1 := by sorry
