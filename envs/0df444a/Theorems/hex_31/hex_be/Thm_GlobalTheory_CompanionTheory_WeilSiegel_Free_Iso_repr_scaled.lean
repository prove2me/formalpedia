-- Prove2me | Theorems.hex_31.hex_be.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Iso_repr_scaled
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.repr_scaled
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:53:48.2446+00:00
-- url     : https://prove2.me/theorems/31be7271-075a-5e04-93c6-13cdcb7b0afe
-- title:
--   Iso: repr scaled
-- statement:
--   The Iso construction uses the repr scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentForm.lean#L231-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentForm.lean#L231-L241

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_76.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.SW.SWIsom
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
omit [NumberField F]

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.repr_scaled (R : Type) [CommRing R] [Algebra F R] {d : ℕ} (b b' : Module.Basis (Fin d) F E) (c : F)
    (h : ∀ y k, b'.repr y k = c * b.repr y k) (y : R ⊗[F] E) (k : Fin d) :
    (Algebra.TensorProduct.basis R b').repr y k =
      algebraMap F R c * (Algebra.TensorProduct.basis R b).repr y k := by sorry
