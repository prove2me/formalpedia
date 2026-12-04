-- Prove2me | Theorems.hex_27.hex_bd.Thm_GroundTheory_Automorphic_GJMatrix_poisson_matrix
-- name    : GroundTheory.Automorphic.GJMatrix.poisson_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:19:17.850051+00:00
-- url     : https://prove2.me/theorems/27bd12cf-d212-54a4-bf07-582a3c484cc1
-- title:
--   GJMatrix: poisson matrix
-- statement:
--   The GJMatrix construction uses the poisson matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L149-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L149-L170

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Matrix
open scoped NumberField.AdeleRing
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}

theorem GroundTheory.Automorphic.GJMatrix.poisson_matrix {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ} (hΦ : Φ ∈ matrixSchwartzBruhat K n) :
    Summable (fun ξ : Matrix (Fin n) (Fin n) K ↦ ‖Φ (ξ.map (algebraMap K 𝔸[K]))‖) ∧
      Summable (fun ξ : Matrix (Fin n) (Fin n) K ↦
        ‖adelicMatrixFourier K Φ (ξ.map (algebraMap K 𝔸[K]))‖) ∧
      ∑' ξ : Matrix (Fin n) (Fin n) K, Φ (ξ.map (algebraMap K 𝔸[K])) =
        ∑' ξ : Matrix (Fin n) (Fin n) K, adelicMatrixFourier K Φ (ξ.map (algebraMap K 𝔸[K])) := by sorry
