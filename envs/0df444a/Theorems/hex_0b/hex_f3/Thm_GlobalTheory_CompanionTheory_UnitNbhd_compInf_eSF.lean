-- Prove2me | Theorems.hex_0b.hex_f3.Thm_GlobalTheory_CompanionTheory_UnitNbhd_compInf_eSF
-- name    : GlobalTheory.CompanionTheory.UnitNbhd.compInf_eSF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:36.427106+00:00
-- url     : https://prove2.me/theorems/0bf3a50d-6eaf-5734-b20c-d0bf8a7d415c
-- title:
--   Unit Nbhd: comp Inf e SF
-- statement:
--   The Unit Nbhd construction uses the comp Inf e SF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenMulEqIdem.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenMulEqIdem.lean#L80-L86

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3e.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalVSum
import Definitions.hex_6b.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenMulEqIdem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNbhd
open PositivityTheory.RgEis (eSF)

theorem GlobalTheory.CompanionTheory.UnitNbhd.compInf_eSF {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (w : InfinitePlace F) :
    compInf F E w (algebraMap (AF F) (AF F ⊗[F] E) (eSF S)) = 1 := by sorry
