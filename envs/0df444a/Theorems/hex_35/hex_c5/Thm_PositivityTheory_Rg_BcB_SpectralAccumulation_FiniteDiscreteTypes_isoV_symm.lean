-- Prove2me | Theorems.hex_35.hex_c5.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_FiniteDiscreteTypes_isoV_symm
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.FiniteDiscreteTypes.isoV_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:38:30.760439+00:00
-- url     : https://prove2.me/theorems/35c56dc7-a48b-51df-845a-03a103862855
-- title:
--   Finite Discrete Types: iso V symm
-- statement:
--   The Finite Discrete Types construction uses the iso V symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/IsometrySymmetry/IsoVSymm.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/IsometrySymmetry/IsoVSymm.lean#L19-L27

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_e8.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFundamentalDomainGLStatement
import Definitions.hex_52.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicNormFiniteNonzeroStatement
import Definitions.hex_72.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalOfNonIsomorphicStatement
import Definitions.hex_56.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSpaceApproximation
import Definitions.hex_2b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSumBoundUniformStatement
import Definitions.hex_a8.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_IsometrySymmetry_IsoVSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.FiniteDiscreteTypes

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.FiniteDiscreteTypes.isoV_symm {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {V V' : Submodule ℂ (Sm E N)}
    (hV : IsStable V) (h : IsoV V V') : IsoV V' V := by sorry
