-- Prove2me | Theorems.hex_2f.hex_0d.Thm_GlobalTheory_Cong_opLin_apply
-- name    : GlobalTheory.Cong.opLin_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:12:12.299884+00:00
-- url     : https://prove2.me/theorems/2f0d96cf-48ed-5d95-8f5b-3a6cbdbb56c5
-- title:
--   Cong: op Lin apply
-- statement:
--   The Cong construction uses the op Lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinearIndependentSimulEigen.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinearIndependentSimulEigen.lean#L37-L39

import Mathlib
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_58.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DefiniteUnitaryRationalHeckeCommuteComplexAutomoStatement
import Definitions.hex_3b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugatesAutomorphicFormSpanFiniteDimensionalStatement
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAutomorphismOrbitMemFiniteExtensionPadicStatement
import Definitions.hex_1a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjIsAutFormU
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Definitions.hex_3a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearIndependentJointEigenvectors
import Definitions.hex_cf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearIndependentSimulEigen
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cong

theorem GlobalTheory.Cong.opLin_apply {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Γ V) (f : Γ →₀ ℂ)
    (v : V) : opLin ρ f v = opOf ρ f v := by sorry
