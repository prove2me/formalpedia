-- Prove2me | Theorems.hex_42.hex_cb.Thm_GroundTheory_Automorphic_GJGlobal_exists_bound_tsum_one
-- name    : GroundTheory.Automorphic.GJGlobal.exists_bound_tsum_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:19:28.533223+00:00
-- url     : https://prove2.me/theorems/42cbc8a6-54d2-53fd-aad7-867bab67963b
-- title:
--   GJGlobal: exists bound tsum one
-- statement:
--   The GJGlobal construction uses the exists bound tsum one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L294-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L294-L336

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.exists_bound_tsum_one {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) {ψ : AdelicGLn.AdelicGL K n → ℂ}
    (hψ : ψ ∈ AutomorphicForm.cuspForms K n) (y : AdelicGLn.AdelicGL K n) :
    ∃ C : ℝ, ∀ g ∈ Reduction.normOneGL K n,
      Summable (fun ξ : Matrix (Fin n) (Fin n) K => ‖Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) *
        ratMat ξ * (g : Matrix (Fin n) (Fin n) 𝔸[K]))‖) ∧
      ‖ψ g‖ * ∑' ξ : Matrix (Fin n) (Fin n) K, ‖Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) *
        ratMat ξ * (g : Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤ C := by sorry
