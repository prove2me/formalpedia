-- Prove2me | Theorems.hex_31.hex_cd.Thm_GlobalTheory_GoodNoChiTr_not_root_of_good
-- name    : GlobalTheory.GoodNoChiTr.not_root_of_good
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:12:33.61605+00:00
-- url     : https://prove2.me/theorems/31cd622a-a717-52b9-8fe8-d7ecb990f609
-- title:
--   Good No Chi Tr: not root of good
-- statement:
--   The Good No Chi Tr construction uses the not root of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodProjectorConvMirabolicAvgEqZero.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodProjectorConvMirabolicAvgEqZero.lean#L25-L38

import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_6d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConvolutionSingleFactorGoodProjectorEqZeroStatement
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicAverageEqCoeffSinglePlaceElementStatement
import Definitions.hex_0f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharacterTeichmullerLabelOfGoodTypesStatement
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_d2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorConvMirabolicAvgEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
noncomputable section
open GlobalTheory GlobalTheory.GoodNoChiTr
open Polynomial

theorem GlobalTheory.GoodNoChiTr.not_root_of_good (N g : ℕ) [Fact g.Prime] {PP J : Type} (f : PP → (ZMod g)[X])
    (χ : PP → J → (ZMod g)ˣ) (h : Formalism.CyclotomicNorms.IsGood N g f χ) (v : PP) (j : J) :
    ¬ (f v).IsRoot (χ v j : ZMod g) := by sorry
