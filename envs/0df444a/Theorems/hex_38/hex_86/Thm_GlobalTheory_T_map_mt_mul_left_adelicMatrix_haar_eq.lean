-- Prove2me | Theorems.hex_38.hex_86.Thm_GlobalTheory_T_map_mt_mul_left_adelicMatrix_haar_eq
-- name    : GlobalTheory.T.map_mt_mul_left_adelicMatrix_haar_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:00:58.482658+00:00
-- url     : https://prove2.me/theorems/3886252e-69e8-528f-841c-f909d5063821
-- title:
--   T: map mt mul left adelic Matrix haar eq
-- statement:
--   The T construction uses the map mt mul left adelic Matrix haar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapMtMulLeftAdelicMatrixHaarEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapMtMulLeftAdelicMatrixHaarEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_25.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMtMulLeftAdelicMatrixHaarEq
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMtMulLeftAdelicMatrixHaarEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.map_mt_mul_left_adelicMatrix_haar_eq : ∀ (D : D7) (V : HSp D) (m : ℕ) (g : GA D V) (μ : Measure (Mx D V.rank m)), μ.IsAddHaarMeasure → μ.map (fun x : Mx D V.rank m => (HMul.hMul (mt V g) (x : Matrix (Fin V.rank) (Fin m) (AE D)) : Mx D V.rank m)) = μ := by sorry
