-- Prove2me | Theorems.hex_1c.hex_fc.Thm_GroundTheory_Automorphic_GJMatrix_mem_localSchwartzBruhatPi
-- name    : GroundTheory.Automorphic.GJMatrix.mem_localSchwartzBruhatPi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:17:04.422879+00:00
-- url     : https://prove2.me/theorems/1cfc32f4-fb83-536e-bd00-f9f1c70090a7
-- title:
--   GJMatrix: mem local Schwartz Bruhat Pi
-- statement:
--   The GJMatrix construction uses the mem local Schwartz Bruhat Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixLocal.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixLocal.lean#L26-L28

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
variable (F) {ι : Type*} [Fintype ι]
omit [Field F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [Fintype ι]

theorem GroundTheory.Automorphic.GJMatrix.mem_localSchwartzBruhatPi {f : (ι → F) → ℂ} :
    f ∈ localSchwartzBruhatPi F ↔ IsLocallyConstant f ∧ HasCompactSupport f := by sorry
