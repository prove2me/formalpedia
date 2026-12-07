-- Prove2me | Theorems.hex_11.hex_1f.Thm_GlobalTheory_ThetaKInv_cA_eq_sigR
-- name    : GlobalTheory.ThetaKInv.cA_eq_sigR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:17:00.923243+00:00
-- url     : https://prove2.me/theorems/111fb562-04b3-590c-8d24-4cdd65869cb9
-- title:
--   Theta KInv: c A eq sig R
-- statement:
--   The Theta KInv construction uses the c A eq sig R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralCompactInvariant.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralCompactInvariant.lean#L40-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryLocallyCompactHausdorff
import Definitions.hex_16.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicUnitaryGroupStabilisersUnimodular
import Definitions.hex_7d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralCompactInvariant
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
open GlobalTheory GlobalTheory.ThetaKInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThetaKInv.cA_eq_sigR (σ : E →ₐ[F] E) (x : AE F E) : cA σ x = sigR (AF F) σ x := by sorry
