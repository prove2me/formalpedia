-- Prove2me | Theorems.hex_2b.hex_a0.Thm_GlobalTheory_UnrTate_completion_norms_mem_aboveF_iff
-- name    : GlobalTheory.UnrTate.completion_norms.mem_aboveF_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:18.812619+00:00
-- url     : https://prove2.me/theorems/2ba03830-f224-5e4c-92a4-1e6163439dae
-- title:
--   completion norms: mem above F iff
-- statement:
--   The completion norms construction uses the mem above F iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEvEqProdNormZpow.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEvEqProdNormZpow.lean#L71-L76

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate GlobalTheory.UnrTate.completion_norms
open GroundTheory.Global.SemiLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrTate.completion_norms.mem_aboveF_iff (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ Formalism.L2.Host.aboveF (L := E) F v ↔ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by sorry
