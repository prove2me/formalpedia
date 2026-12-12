-- Prove2me | Theorems.hex_29.hex_40.Thm_GlobalTheory_CompanionTheory_Conc_LevAt_aT_eq_lev
-- name    : GlobalTheory.CompanionTheory.Conc.LevAt.aT_eq_lev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:42:45.19006+00:00
-- url     : https://prove2.me/theorems/2940cd3f-bae6-5937-ad27-a76ccb0f7d08
-- title:
--   Lev At: a T eq lev
-- statement:
--   The Lev At construction uses the a T eq lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusElementLeviEmbedding.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusElementLeviEmbedding.lean#L16-L27

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_90.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_CommonEigenvectors_KillPoly
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_da.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_CasimirOnParabolicInduction
import Definitions.hex_97.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieOneLMemZalg
import Definitions.hex_e1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStableBdSub
import Definitions.hex_26.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusElementLeviEmbedding
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conc GlobalTheory.CompanionTheory.Conc.LevAt

theorem GlobalTheory.CompanionTheory.Conc.LevAt.aT_eq_lev (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (t : ℝ) :
    aT E (r + s) r t = GlobalTheory.CompanionTheory.CTFin.lev (Ad E) r s (aT E r r t, 1) := by sorry
