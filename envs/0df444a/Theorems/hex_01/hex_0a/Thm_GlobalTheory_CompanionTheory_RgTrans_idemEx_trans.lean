-- Prove2me | Theorems.hex_01.hex_0a.Thm_GlobalTheory_CompanionTheory_RgTrans_idemEx_trans
-- name    : GlobalTheory.CompanionTheory.RgTrans.idemEx_trans
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:27:06.919584+00:00
-- url     : https://prove2.me/theorems/010a32bb-b7d0-5460-8876-27fce6d22b85
-- title:
--   Rg Trans: idem Ex trans
-- statement:
--   The Rg Trans construction uses the idem Ex trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdemExTrans.lean#L28-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdemExTrans.lean#L28-L63

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_53.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemHROfGram
import Definitions.hex_a9.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameCompletes
import Definitions.hex_6b.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenMulEqIdem
import Definitions.hex_98.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFreeFramePairs
import Definitions.hex_3f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdemExTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTrans

theorem GlobalTheory.CompanionTheory.RgTrans.idemEx_trans : IdemEx → Trans := by sorry
