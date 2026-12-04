-- Prove2me | Theorems.hex_08.hex_ad.Thm_GlobalTheory_DetNorm_local_norm
-- name    : GlobalTheory.DetNorm.local_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:42:58.674588+00:00
-- url     : https://prove2.me/theorems/08ad3dd5-7349-5671-8a33-af8bd0493d1e
-- title:
--   Det Norm: local norm
-- statement:
--   The Det Norm construction uses the local norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneTmulSmulEqAddOfAlgebraMapEqAdd.lean#L38-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneTmulSmulEqAddOfAlgebraMapEqAdd.lean#L38-L68

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.Examples₂
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.DetNorm.local_norm (v : HeightOneSpectrum (𝓞 H.F)) (u : v.adicCompletionIntegers H.F) (hu : IsUnit u) :
    ∃ S T : v.adicCompletion H.F,
      (((H.d : ℤ) : 𝓞 H.F) ∉ v.asIdeal →
        S ∈ v.adicCompletionIntegers H.F ∧ T ∈ v.adicCompletionIntegers H.F) ∧
      S * S + S * T + ((adelNd H : ℤ) : v.adicCompletion H.F) * (T * T) = u := by sorry
