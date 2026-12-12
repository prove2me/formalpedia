-- Prove2me | Theorems.hex_40.hex_90.Thm_GlobalTheory_AV_TorsKer_pow_eq_one_of_points
-- name    : GlobalTheory.AV.TorsKer.pow_eq_one_of_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:11.841241+00:00
-- url     : https://prove2.me/theorems/40902b17-41ad-5a5c-ae3e-e54bed4be2ec
-- title:
--   Tors Ker: pow eq one of points
-- statement:
--   The Tors Ker construction uses the pow eq one of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowEqOneOfPoints.lean#L15-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowEqOneOfPoints.lean#L15-L88

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartImagePullback
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqOneOfPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.TorsKer

theorem GlobalTheory.AV.TorsKer.pow_eq_one_of_points : ∀ (K : Type) [Field K] (A C : AbVar K) (f : A ⟶ C) (n m : ℕ), (n : K) ≠ 0 →
    (∀ x : A.Pt, x ^ n = 1 → x ≫ f.hom = 1 → x ^ m = 1) →
    ∀ (T : Over (Sp K)) (x : T ⟶ A.X), x ^ n = 1 → x ≫ f.hom = 1 → x ^ m = 1 := by sorry
