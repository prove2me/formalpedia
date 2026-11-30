-- Prove2me | Theorems.hex_27.hex_83.Thm_GroundTheory_Automorphic_GJMatrix_localFourierPi_localFourierPi
-- name    : GroundTheory.Automorphic.GJMatrix.localFourierPi_localFourierPi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:10:39.010204+00:00
-- url     : https://prove2.me/theorems/27831397-fe72-49fd-9e36-0d3a45be7e1d
-- title:
--   GJMatrix: local Fourier Pi local Fourier Pi
-- statement:
--   The GJMatrix construction uses the local Fourier Pi local Fourier Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixLocal.lean#L166-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixLocal.lean#L166-L188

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
variable [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι] (ψ : AddChar F Circle)
variable {ψ}
variable (hψ : Continuous ψ)
include hψ
variable (hψ1 : ψ ≠ 1)
include hψ1

theorem GroundTheory.Automorphic.GJMatrix.localFourierPi_localFourierPi {f : (ι → F) → ℂ} (hf : f ∈ localSchwartzBruhatPi F) :
    localFourierPi ψ (localFourierPi ψ f) = fun x ↦ f (-x) := by sorry
