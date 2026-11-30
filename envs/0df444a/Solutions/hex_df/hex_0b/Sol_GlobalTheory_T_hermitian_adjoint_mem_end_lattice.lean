-- Prove2me | solution 1 for GlobalTheory.T.hermitian_adjoint_mem_end_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:53.91773+00:00
-- url     : https://prove2.me/submissions/aa4acd21-50bc-4bcd-9f15-90277f76231c

import Mathlib
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointMemEndLattice
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_4c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointMemEndLatticeStatement
import Theorems.hex_de.hex_98.Thm_GlobalTheory_LieDisc_hAdj_mem_endLat_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (Y : Matrix (Fin r) (Fin r) E), SelfDualLat G Λ → Y ∈ endLat Λ → hAdj G Y ∈ endLat Λ := by
  first | exact @GlobalTheory.LieDisc.hAdj_mem_endLat_main | exact GlobalTheory.LieDisc.hAdj_mem_endLat_main | (intros; apply GlobalTheory.LieDisc.hAdj_mem_endLat_main <;> assumption)
end _root_.GlobalTheory.T
