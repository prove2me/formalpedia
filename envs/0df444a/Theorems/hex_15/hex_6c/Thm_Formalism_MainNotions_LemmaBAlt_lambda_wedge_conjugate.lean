-- Prove2me | Theorems.hex_15.hex_6c.Thm_Formalism_MainNotions_LemmaBAlt_lambda_wedge_conjugate
-- name    : Formalism.MainNotions.LemmaBAlt.lambda_wedge_conjugate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:15:37.692133+00:00
-- url     : https://prove2.me/theorems/156cb176-52de-5a29-a3ac-5a4dffddf55b
-- title:
--   Lemma BAlt: lambda wedge conjugate
-- statement:
--   The Lemma BAlt construction uses the lambda wedge conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L460-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L460-L468

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.lambda_wedge_conjugate (u v : Fin n → P) (θ : P) (b : Fin n) :
    lambdaOperator u v θ * exteriorWedge P b = (exteriorWedge P b + ((θ - 1) * u b) • totalWedge v) * lambdaOperator u v θ := by sorry
