-- Prove2me | Theorems.hex_15.hex_fd.Thm_GlobalTheory_SchurExt_psi_sFin_of_mem
-- name    : GlobalTheory.SchurExt.psi_sFin_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:31:45.038582+00:00
-- url     : https://prove2.me/theorems/15fd4a74-f43f-57e8-9d84-daeeda6ffa25
-- title:
--   Schur Ext: psi s Fin of mem
-- statement:
--   The Schur Ext construction uses the psi s Fin of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionSmoothRightInvariant.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurFunctionSmoothRightInvariant.lean#L32-L37

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_c7.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitBlockDetOfConjLower
import Definitions.hex_14.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNhdsOneConjLowerUnipotentSchurBlocksSmallStatement
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowFiniteMemCompactOnSupportStatement
import Definitions.hex_50.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstColumnInvFiniteMemCompactOnSupportStatement
import Definitions.hex_4d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementMemAdelicGLSupportedAtFinitePlaceStatement
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionSmoothRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.SchurExt.psi_sFin_of_mem {z : Af E} (hz : z ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 E) E) : psi (sFin E z) = 1 := by sorry
