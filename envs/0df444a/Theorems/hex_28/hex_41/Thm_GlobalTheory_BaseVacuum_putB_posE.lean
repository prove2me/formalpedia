-- Prove2me | Theorems.hex_28.hex_41.Thm_GlobalTheory_BaseVacuum_putB_posE
-- name    : GlobalTheory.BaseVacuum.putB_posE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:48:12.313306+00:00
-- url     : https://prove2.me/theorems/2841d10b-8820-5057-ac80-e6e90061f1e5
-- title:
--   Base Vacuum: put B pos E
-- statement:
--   The Base Vacuum construction uses the put B pos E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalBasisBlockVacuumLatticeBasisFamily.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalBasisBlockVacuumLatticeBasisFamily.lean#L16-L19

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

theorem GlobalTheory.BaseVacuum.putB_posE (D : D7) {n n' : ℕ} (k : Fin n' × Fin n) (x : Fin 4 → D.host.E)
    (p : (Fin n' × Fin n) × Fin 4) :
    putB D k x (posE n n' p).1 (posE n n' p).2 = if p.1 = k then x p.2 else 0 := by sorry
