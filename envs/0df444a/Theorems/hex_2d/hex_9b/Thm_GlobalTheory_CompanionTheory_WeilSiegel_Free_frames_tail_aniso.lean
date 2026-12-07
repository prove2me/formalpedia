-- Prove2me | Theorems.hex_2d.hex_9b.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_frames_tail_aniso
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.frames_tail_aniso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:43:11.19181+00:00
-- url     : https://prove2.me/theorems/2d9ba1df-a1a5-58b5-aee1-d116dbcc47fa
-- title:
--   Free: frames tail aniso
-- statement:
--   The Free construction uses the frames tail aniso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeil/ArchimedeanSiegelWeil/PlaceIntegrals/SiegelWeilFreeOfBlockNonemptyFrames.lean#L384-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeil/ArchimedeanSiegelWeil/PlaceIntegrals/SiegelWeilFreeOfBlockNonemptyFrames.lean#L384-L417

import Mathlib
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMMemFramesEIff
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_8a.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SplitAnisotropic
import Definitions.hex_16.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalar
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_9f.hex_47.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentTarget
import Definitions.hex_5a.hex_96.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_BlockOneDetHermitianGram
import Definitions.hex_9e.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentFormStatement
import Definitions.hex_47.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrixStatement
import Definitions.hex_f0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeExtendByScalarBlockStatement
import Definitions.hex_a7.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientRankIncreaseStatement
import Definitions.hex_6d.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeZeroRankOneOfThreeLeStatement
import Definitions.hex_2a.hex_1c.Def_Development_WeilBound_CoreStatements_ThetaDilations_ContinuousPm
import Definitions.hex_29.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_SiegelWeilFreeOfBlockNonemptyFrames
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable [NumberField F] [NumberField E]

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.frames_tail_aniso (σ : E →ₐ[F] E) {M n : ℕ} (J₁ : Matrix (Fin M) (Fin M) E)
    (T₁ : Matrix (Fin n) (Fin n) E) (s : E) (hs : s ≠ 0) (X : Fin (n + 1) → Fin (M + 1) → E)
    (hX : X ∈ framesE σ (blockOne s J₁) (blockOne s T₁))
    (h0 : X 0 = Fin.cons 1 (fun _ => 0)) :
    (fun (a : Fin n) (i : Fin M) => X a.succ i.succ) ∈ framesE σ J₁ T₁ := by sorry
