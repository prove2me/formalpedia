-- Prove2me | Theorems.hex_2d.hex_38.Thm_GlobalTheory_CompanionTheory_AlgRich_isClosedEmbedding_jn
-- name    : GlobalTheory.CompanionTheory.AlgRich.isClosedEmbedding_jn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:53:22.936752+00:00
-- url     : https://prove2.me/theorems/2d3875c2-37f6-5b4a-bfe4-d91acf35561b
-- title:
--   Alg Rich: is Closed Embedding jn
-- statement:
--   The Alg Rich construction uses the is Closed Embedding jn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousMulLeftFin.lean#L132-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousMulLeftFin.lean#L132-L166

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_04.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperateMultiplierPreservesSchwartz
import Definitions.hex_14.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroCoefficientTotal
import Definitions.hex_3f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEqSmulOfInvariant
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
import Definitions.hex_5d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnipotentAtTauMemStabilizer
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSmallCompactLevelSymplecticCharacterTrivia
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_54.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntOffOfSmul
import Definitions.hex_af.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulLeftFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology SchwartzMap
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlgRich
variable {D : D7}
variable {a r t n : ℕ} {S : Finset (Pl D)} {e : AE D}

theorem GlobalTheory.CompanionTheory.AlgRich.isClosedEmbedding_jn (hn : r + t = n) (e : AE D) :
    Topology.IsClosedEmbedding (fun z : XS D a r t e => jn hn z.1.1 z.1.2) := by sorry
