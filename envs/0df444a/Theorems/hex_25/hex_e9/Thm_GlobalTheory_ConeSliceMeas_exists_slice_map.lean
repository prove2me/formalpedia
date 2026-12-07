-- Prove2me | Theorems.hex_25.hex_e9.Thm_GlobalTheory_ConeSliceMeas_exists_slice_map
-- name    : GlobalTheory.ConeSliceMeas.exists_slice_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:47:53.082982+00:00
-- url     : https://prove2.me/theorems/25e93b03-1734-5774-920a-1a7d167c268c
-- title:
--   Cone Slice Meas: exists slice map
-- statement:
--   The Cone Slice Meas construction uses the exists slice map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseATwo.lean#L23-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseATwo.lean#L23-L57

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuous
import Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseA
import Definitions.hex_dd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseATwo
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeSliceMeas
open GlobalTheory.ConeMeasV GlobalTheory.ConeMeasSmall
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ConeSliceMeas.exists_slice_map {κ : Type} [Fintype κ] (x : κ → AF F) :
    ∃ S : ((κ → AF F) → ℂ) →ₗ[ℂ] SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ,
      (∀ Φ ∈ schA F κ, ∀ t, S Φ t = Φ (x + GlobalTheory.ThetaTransform.embR t)) ∧
      ∀ T : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ →L[ℂ] ℂ, T.toLinearMap ∘ₗ S ∈ (adeleClass F).adm κ := by sorry
