-- Prove2me | Theorems.hex_1d.hex_81.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_lpOfChar_lpTwist
-- name    : PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.lpOfChar_lpTwist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:08.35223+00:00
-- url     : https://prove2.me/theorems/1d818f2e-d70e-5f88-a7be-0ce37492ceeb
-- title:
--   Depth Zero Glueing: lp Of Char lp Twist
-- statement:
--   The Depth Zero Glueing construction uses the lp Of Char lp Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/IsTateEpsUnramTwist.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/IsTateEpsUnramTwist.lean#L37-L45

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_88.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTransportFieldIso
import Definitions.hex_48.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerDegreeZero
import Definitions.hex_96.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneInductionPrincipleStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InducedRepresentationCharacterStatement
import Definitions.hex_76.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneOfFiniteImageStatement
import Definitions.hex_11.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultiplicativeVirtualCharacterStatement
import Definitions.hex_ca.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalExtensionOfFiniteIndexWeilSubgroupStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneSumTwistCompat
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_9a.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsTateEpsUnramTwist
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
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.lpOfChar_lpTwist {p q r : Weil h →* ℂˣ} (hp : GlobalTheory.WeilDeligne.IsSmooth p)
    (hq : GlobalTheory.WeilDeligne.IsSmooth q) (hr : GlobalTheory.WeilDeligne.IsSmooth r) (e : ∀ σ, p σ * q σ = r σ) :
    (WD.lpOfChar h p hp).lpTwist q hq = WD.lpOfChar h r hr := by sorry
