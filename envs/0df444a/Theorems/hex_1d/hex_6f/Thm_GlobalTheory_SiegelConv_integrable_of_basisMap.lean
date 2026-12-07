-- Prove2me | Theorems.hex_1d.hex_6f.Thm_GlobalTheory_SiegelConv_integrable_of_basisMap
-- name    : GlobalTheory.SiegelConv.integrable_of_basisMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:00:10.884762+00:00
-- url     : https://prove2.me/theorems/1d6f2ea3-2a5a-588e-a64e-9ec538ebe453
-- title:
--   Siegel Conv: integrable of basis Map
-- statement:
--   The Siegel Conv construction uses the integrable of basis Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelHaarIntegrableBasis.lean#L34-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelHaarIntegrableBasis.lean#L34-L55

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_90.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelHaarIntegrableBasis
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
noncomputable section
open GlobalTheory GlobalTheory.SiegelConv
open GlobalTheory.SiegelAvg
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
attribute [local instance] GlobalTheory.SiegelConv.topRingAEBasis

theorem GlobalTheory.SiegelConv.integrable_of_basisMap (f : (Fin n → AE F E) → ℂ) (μ : @Measure (Fin n → AE F E) (borel _))
    (hμ : IsHaarB μ)
    (hf : ∀ ν : @Measure (Fin n × Fin (Module.finrank F E) → AF F) (borel _), IsHaarB ν →
      (letI : MeasurableSpace (Fin n × Fin (Module.finrank F E) → AF F) := borel _;
        Integrable (fun t => f (basisMap F E n t)) ν)) :
    (letI : MeasurableSpace (Fin n → AE F E) := borel _; Integrable f μ) := by sorry
