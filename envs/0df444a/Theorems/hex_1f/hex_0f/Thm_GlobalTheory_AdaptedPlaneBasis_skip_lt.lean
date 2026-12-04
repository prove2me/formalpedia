-- Prove2me | Theorems.hex_1f.hex_0f.Thm_GlobalTheory_AdaptedPlaneBasis_skip_lt
-- name    : GlobalTheory.AdaptedPlaneBasis.skip_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:12:10.252332+00:00
-- url     : https://prove2.me/theorems/1f0f83ad-2be3-5559-8dc2-a16573d935ba
-- title:
--   Adapted Plane Basis: skip lt
-- statement:
--   The Adapted Plane Basis construction uses the skip lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementSplitBasis.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementSplitBasis.lean#L51-L52

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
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
noncomputable section
open GlobalTheory GlobalTheory.AdaptedPlaneBasis
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdaptedPlaneBasis.skip_lt {i₀ i₁ j k : ℕ} (h : j < k) : skip i₀ i₁ j < skip i₀ i₁ k := by sorry
