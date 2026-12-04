-- Prove2me | Theorems.hex_07.hex_c6.Thm_GlobalTheory_CompanionTheory_SPartTensor_rTensor_rTensor_of_rightInverse
-- name    : GlobalTheory.CompanionTheory.SPartTensor.rTensor_rTensor_of_rightInverse
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:29:36.380553+00:00
-- url     : https://prove2.me/theorems/07c61dd3-88d5-53ce-8d0c-709aea0beeca
-- title:
--   SPart Tensor: r Tensor r Tensor of right Inverse
-- statement:
--   The SPart Tensor construction uses the r Tensor r Tensor of right Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvFinSSOneNot.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvFinSSOneNot.lean#L43-L48

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SPartTensor
variable {F E A R : Type} [Field F] [Field E] [Algebra F E] [CommRing A] [Algebra F A] [CommRing R] [Algebra F R]

theorem GlobalTheory.CompanionTheory.SPartTensor.rTensor_rTensor_of_rightInverse (p : A →ₐ[F] R) (s : R →ₗ[F] A) (h : ∀ r, p (s r) = r) (y : R ⊗[F] E) :
    tP p (tQ s y) = y := by sorry
