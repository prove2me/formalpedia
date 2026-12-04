-- Prove2me | Theorems.hex_46.hex_f3.Thm_GlobalTheory_BaseVacuum_orthonormal_bas
-- name    : GlobalTheory.BaseVacuum.orthonormal_bas
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:59:12.536819+00:00
-- url     : https://prove2.me/theorems/46f3c252-b614-5239-86f7-d484bb0bde94
-- title:
--   Base Vacuum: orthonormal bas
-- statement:
--   The Base Vacuum construction uses the orthonormal bas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalBasisBlockVacuumLatticeBasisFamily.lean#L70-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalBasisBlockVacuumLatticeBasisFamily.lean#L70-L88

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_e6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalBasisBlockVacuumLatticeBasisFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
noncomputable section
open GlobalTheory GlobalTheory.BaseVacuum
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem GlobalTheory.BaseVacuum.orthonormal_bas (B : Base D cc δ) (n n' : ℕ) : TaylorLogMetric.Orthonormal D (bas B n n') := by sorry
