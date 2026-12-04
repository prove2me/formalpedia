-- Prove2me | Theorems.hex_35.hex_c7.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_exists_dec_fin
-- name    : GlobalTheory.CompanionTheory.NullFr.FieldDec.exists_dec_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:31:03.007035+00:00
-- url     : https://prove2.me/theorems/35c73a34-91ec-5157-9f94-7adc8aeb8e11
-- title:
--   Field Dec: exists dec fin
-- statement:
--   The Field Dec construction uses the exists dec fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompInfSingleInfSelf.lean#L211-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompInfSingleInfSelf.lean#L211-L221

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_03.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompInfSingleInfSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.FieldDec
open scoped TensorProduct
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable [NumberField E]

theorem GlobalTheory.CompanionTheory.NullFr.FieldDec.exists_dec_fin (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → AF F ⊗[F] E),
      IsFieldDec (GlobalTheory.AdelicU.Supp.singleTens E v 1) f ∧ ∀ j, NonDiscreteAt (f j) := by sorry
