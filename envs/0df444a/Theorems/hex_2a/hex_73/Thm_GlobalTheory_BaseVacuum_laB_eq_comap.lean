-- Prove2me | Theorems.hex_2a.hex_73.Thm_GlobalTheory_BaseVacuum_laB_eq_comap
-- name    : GlobalTheory.BaseVacuum.laB_eq_comap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:03:57.757471+00:00
-- url     : https://prove2.me/theorems/2a736dca-d9b1-5f3f-a4c6-796cc82b733d
-- title:
--   Base Vacuum: la B eq comap
-- statement:
--   The Base Vacuum construction uses the la B eq comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVacuumLatticeEqComapStandardLattice.lean#L44-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVacuumLatticeEqComapStandardLattice.lean#L44-L80

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_82.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeEqComapStandardLattice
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
open GlobalTheory GlobalTheory.BaseVacuum

theorem GlobalTheory.BaseVacuum.laB_eq_comap : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (n n' : ℕ),
    StandardLatticesGL3.LaB D (TaylorLogMetric.tor0 D cc δ) (bas B n n') =
      (stdLat B.L (Ix D n n')).comap (phi B n n' : TaylorLogMetric.VC D (n * 2) (n' * 2) →ₗ[ℂ] (Ix D n n' → ℂ)).toAddMonoidHom := by sorry
