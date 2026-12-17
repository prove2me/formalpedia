-- Prove2me | Theorems.hex_09.hex_d8.Thm_PositivityTheory_PfSWUS_HUnfold_sect_eq
-- name    : PositivityTheory.PfSWUS.HUnfold.sect_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:04:24.928596+00:00
-- url     : https://prove2.me/theorems/09d808f8-9bbd-52f8-a26d-aa9a8ca980b9
-- title:
--   HUnfold: sect eq
-- statement:
--   The HUnfold construction uses the sect eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/RationalHermitianCountable/CountableRatHerm.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/RationalHermitianCountable/CountableRatHerm.lean#L53-L56

import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilSchrodingerRealParameter
import Definitions.hex_62.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCell
import Definitions.hex_db.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentMapContinuousAdditive
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_dd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqZeroOfFourierCoefficientsVanish
import Definitions.hex_c2.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFourierUnfoldingStatement
import Definitions.hex_1c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCellInvariantUnipotentStatement
import Definitions.hex_24.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellCosetsHermitianParamStatement
import Definitions.hex_29.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorizationStatement
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_5e.hex_5f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_RationalHermitianCountable_CountableRatHerm
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ef.hex_42.Thm_GlobalTheory_SiegelWeilLitCompare_sect_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HUnfold
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect GlobalTheory.StdUnn.PolesModel GlobalTheory.StdUnn.HeightExists GlobalTheory.Eis
open PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SwUnf GlobalTheory.CompanionTheory.HermPoisson GlobalTheory.CompanionTheory.SiegelUnip
variable {D : D7} {n : ℕ}

theorem PositivityTheory.PfSWUS.HUnfold.sect_eq {θ : InfFam D} {V : HSp D} (ω : G D n →* Module.End ℂ (schwartzA θ V.rank n)) (H : G D n → ℝ≥0)
    (Φ : schwartzA θ V.rank n) (z : ℂ) :
    sect ω H Φ z = stdSec H (fun g : G D n => (ω g Φ).1 0) (s0 V n) z := by sorry
