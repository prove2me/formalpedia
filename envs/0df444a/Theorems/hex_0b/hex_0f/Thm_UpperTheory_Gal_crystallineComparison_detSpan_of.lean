-- Prove2me | Theorems.hex_0b.hex_0f.Thm_UpperTheory_Gal_crystallineComparison_detSpan_of
-- name    : UpperTheory.Gal.crystallineComparison.detSpan_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:40:57.941732+00:00
-- url     : https://prove2.me/theorems/0b0f0076-8553-5db5-bf3d-a8e7c0fa267f
-- title:
--   crystalline Comparison: det Span of
-- statement:
--   The crystalline Comparison construction uses the det Span of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PDetSpan.lean#L9-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PDetSpan.lean#L9-L55

import Mathlib
import Definitions.hex_f3.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_CommonModel
import Definitions.hex_57.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableDieudonneModuleSpansTensorPeriodRingStatement
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPstAtOfIsSstAt
import Definitions.hex_de.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PDetSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module
open UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.detSpan_of :
    CoFacts → SpanS := by sorry
