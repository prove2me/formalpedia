-- Prove2me | Theorems.hex_27.hex_a8.Thm_CompanionTheory_WaveGrid_WAt_normSq_le_sum
-- name    : CompanionTheory.WaveGrid.WAt.normSq_le_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:32:54.215789+00:00
-- url     : https://prove2.me/theorems/27a8623d-f8e1-5f15-a92c-48dc9dce50fa
-- title:
--   WAt: norm Sq le sum
-- statement:
--   The WAt construction uses the norm Sq le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/CoefOfOfWsp.lean#L130-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/CoefOfOfWsp.lean#L130-L156

import Definitions.hex_79.hex_f2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SpanBall
import Definitions.hex_45.hex_50.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EigStrOfMem
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
import Definitions.hex_29.hex_5a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_BigCellDerivativeExpansionOfIsDSOfCoefOf
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_07.hex_7d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefOfOfWsp
import Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box
import Theorems.hex_ef.hex_f5.Thm_CompanionTheory_LimBd_Main_wsp_orth
import Theorems.hex_c9.hex_1c.Thm_CompanionTheory_WaveGrid_MomL_ew_sum_le
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WAt
open MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.QuantumDeterminants CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open CompanionTheory.WaveGrid.MomL (mnr momL ew_sum_le)
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT KDecay Wsp Letters IsCoef wsp_orth gap_of_box CoefCC CoefEig PhZero BetaInfZero)
open scoped InnerProductSpace ENNReal
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem CompanionTheory.WaveGrid.WAt.normSq_le_sum (hk : 2 ≤ k) (D : B.RealPlaceData k r Wp Wq) {A : ℝ} (hA : B.AB k r ≤ A) {ι : Type} (S : Finset ι)
    (F : ι → B.Mat k r → (Wq →L[ℂ] Wp)) (hF : ∀ i ∈ S, B.InCC A 5 (F i))
    (ho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B.beta D (F i) (F j) = 0) {i : ι} (hi : i ∈ S) :
    B.normSq D (F i) ≤ B.normSq D (∑ j ∈ S, F j) := by sorry
