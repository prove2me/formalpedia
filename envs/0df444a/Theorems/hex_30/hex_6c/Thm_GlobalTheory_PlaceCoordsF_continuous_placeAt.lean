-- Prove2me | Theorems.hex_30.hex_6c.Thm_GlobalTheory_PlaceCoordsF_continuous_placeAt
-- name    : GlobalTheory.PlaceCoordsF.continuous_placeAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:52:39.613581+00:00
-- url     : https://prove2.me/theorems/306c580d-f6c6-5792-9b79-33b756b39b7d
-- title:
--   Place Coords F: continuous place At
-- statement:
--   The Place Coords F construction uses the continuous place At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousPlaceAt.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousPlaceAt.lean#L29-L31

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_11.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPlaceAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PlaceCoordsF
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.PlaceCoordsF.continuous_placeAt (v : HeightOneSpectrum (𝓞 F)) : Continuous (placeAt v) := by sorry
