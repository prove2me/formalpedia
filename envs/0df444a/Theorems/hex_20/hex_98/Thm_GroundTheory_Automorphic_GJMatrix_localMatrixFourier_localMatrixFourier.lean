-- Prove2me | Theorems.hex_20.hex_98.Thm_GroundTheory_Automorphic_GJMatrix_localMatrixFourier_localMatrixFourier
-- name    : GroundTheory.Automorphic.GJMatrix.localMatrixFourier_localMatrixFourier
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:17:04.332191+00:00
-- url     : https://prove2.me/theorems/20980b1a-0f38-5b37-8430-95fd584f620a
-- title:
--   GJMatrix: local Matrix Fourier local Matrix Fourier
-- statement:
--   The GJMatrix construction uses the local Matrix Fourier local Matrix Fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixLocal.lean#L241-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixLocal.lean#L241-L266

import Mathlib
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.LocalField GroundTheory.Automorphic.GodementJacquet MeasureTheory Measure Filter Topology Matrix
noncomputable section
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {n : ℕ}
variable [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle)

theorem GroundTheory.Automorphic.GJMatrix.localMatrixFourier_localMatrixFourier {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {Φ : Matrix (Fin n) (Fin n) F → ℂ} (hΦ : IsSchwartzBruhat Φ)
    (x : Matrix (Fin n) (Fin n) F) :
    localMatrixFourier ψ (localMatrixFourier ψ Φ) x = Φ (-x) := by sorry
