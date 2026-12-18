-- Prove2me | Theorems.hex_1d.hex_5d.Thm_GlobalTheory_CompanionTheory_CompConjPlace_isLocComp_conjDual
-- name    : GlobalTheory.CompanionTheory.CompConjPlace.isLocComp_conjDual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:28.475455+00:00
-- url     : https://prove2.me/theorems/1d5d3eb4-451e-512a-84bf-4ad10a9e5a7f
-- title:
--   Comp Conj Place: is Loc Comp conj Dual
-- statement:
--   The Comp Conj Place construction uses the is Loc Comp conj Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveInvTranspose.lean#L130-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveInvTranspose.lean#L130-L180

import Mathlib
import Definitions.hex_90.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_UniqueSaturation_DescentOffPrescribedPlaces
import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Definitions.hex_cf.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_PeakCone
import Definitions.hex_c3.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadSplit
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_e1.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivContraLocComp
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsThetaPull
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_fb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveInvTranspose
import Theorems.hex_e5.hex_e5.Thm_Formalism_HermitianLatticeCounting_Final_S8_conjDual
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open GlobalTheory.SplitPts
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompConjPlace
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorLiftConclusion
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {w : Pl E}

theorem GlobalTheory.CompanionTheory.CompConjPlace.isLocComp_conjDual (π : CuspSub E n) (hπ : GlobalTheory.ContraPair.DualIsConj π) {τ : SmIrr (GLw n w)}
    (hτ : π.IsLocComp w τ) : π.IsLocComp (conjSrc (conjE E) w) (conjDual τ) := by sorry
