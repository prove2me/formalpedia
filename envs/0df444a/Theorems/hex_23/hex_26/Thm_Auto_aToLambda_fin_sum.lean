-- Prove2me | Theorems.hex_23.hex_26.Thm_Auto_aToLambda_fin_sum
-- name    : Auto.aToLambda_fin_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:39:19.066123+00:00
-- url     : https://prove2.me/theorems/23262880-adc4-5fef-8c92-9fc6d12a12e3
-- title:
--   Auto: a To Lambda fin sum
-- statement:
--   A finite-family version of `aToLambda`. It uses one common determinant-one
--   coordinate transform of `f` for every kernel, so a finite square sum of
--   twisted averages becomes a single first prism form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L814-L850
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L814-L850

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda

theorem Auto.aToLambda_fin_sum {n J : ℕ} (hn : 1 ≤ n)
    (phi : Fin J → SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    ∃ F : Fin n → SchwartzMap (RealVector n) ℝ,
      (∀ i, ∀ p : ℝ≥0∞, eLpNorm (F i) p volume = eLpNorm (f i) p volume) ∧
      (∑ j, eLpNorm (twistedAverage (phi j) (fun i x ↦ f i x)) 2 volume ^ 2) =
        ENNReal.ofReal
          (prismForm n 1 (by omega) hn
            (fun y ↦ ∑ j, phi j (y.1 0) * phi j (y.2 0))
            (fun i x ↦ F i x)) := by sorry
