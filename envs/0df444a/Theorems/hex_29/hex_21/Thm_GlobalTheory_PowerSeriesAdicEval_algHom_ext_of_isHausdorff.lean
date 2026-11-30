-- Prove2me | Theorems.hex_29.hex_21.Thm_GlobalTheory_PowerSeriesAdicEval_algHom_ext_of_isHausdorff
-- name    : GlobalTheory.PowerSeriesAdicEval.algHom_ext_of_isHausdorff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:01:04.660492+00:00
-- url     : https://prove2.me/theorems/29219028-d36d-45b4-8dbf-eb501c288e37
-- title:
--   Power Series Adic Eval: alg Hom ext of is Hausdorff
-- statement:
--   The Power Series Adic Eval construction uses the alg Hom ext of is Hausdorff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfIsHausdorff.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfIsHausdorff.lean#L29-L44

import Mathlib
import Definitions.hex_ac.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfIsHausdorff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerSeriesAdicEval
open PowerSeries

theorem GlobalTheory.PowerSeriesAdicEval.algHom_ext_of_isHausdorff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) [h : IsHausdorff I A] (f f' : PowerSeries R →ₐ[R] A)
    (hX : f PowerSeries.X = f' PowerSeries.X) (hy : f PowerSeries.X ∈ I) : f = f' := by sorry
