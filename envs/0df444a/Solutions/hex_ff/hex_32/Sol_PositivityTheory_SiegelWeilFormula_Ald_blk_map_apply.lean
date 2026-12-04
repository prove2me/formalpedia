-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.blk_map_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:21:32.244497+00:00
-- url     : https://prove2.me/submissions/66c66166-87ef-44d6-901b-84e131d1ac94

import Definitions.hex_73.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Em0Injective
import Definitions.hex_b6.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_BlockIndexInrLast
import Theorems.hex_8b.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_Ald_eB_map
import Theorems.hex_15.hex_4c.Thm_PositivityTheory_SiegelWeilFormula_Ald_blk_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
variable {R : Type*}
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution [Zero R] {N n : ℕ} (h : n + 1 = N) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (u v : Fin n ⊕ Fin n) :
    blk h M P (Sum.map (em0 h) (em0 h) u) (Sum.map (em0 h) (em0 h) v) = M u v := by
  rw [PositivityTheory.SiegelWeilFormula.Ald.blk_apply, PositivityTheory.SiegelWeilFormula.Ald.eB_map, PositivityTheory.SiegelWeilFormula.Ald.eB_map]
  rfl
end PositivityTheory.SiegelWeilFormula.Ald
